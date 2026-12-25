(in-package #:constraint-logic-protocol)

;;; Open positions and the static termination check.

(defun fact-pattern (fact)
  "The pattern of FACT: a constrained fact, (:constrained ATOM constraint...) or an atom."
  (cond ((typep fact 'constrained-fact) (constrained-fact-pattern fact))
        ((and (consp fact) (eq (first fact) :constrained) (consp (rest fact))) (second fact))
        (t fact)))

(defun open-position-p (table relation index)
  "True when position INDEX of RELATION is in TABLE, a list of (relation . index)."
  (member-if (lambda (entry) (and (equal (car entry) relation) (= (cdr entry) index))) table))

(defun constraint-variable-candidate-p (variable rule table)
  "Can VARIABLE of RULE be a constraint variable? True when it occurs in no positive body atom at a position
that is not open in TABLE."
  (loop for atom in (rule-positive-atoms rule)
        never (loop for argument in (lp:atom-args atom)
                    for index from 0
                    thereis (and (eq argument variable)
                                 (not (open-position-p table (lp:atom-relation atom) index))))))

(defun open-position-table (rules patterns)
  "The open positions of the checked RULES and the fact PATTERNS as a list of (relation . index): the least set
that holds every position at which a pattern has a variable and every position of a head variable that no
positive body atom has at a position that is not open."
  (let ((table '()))
    (flet ((open-position (relation index)
             (unless (open-position-p table relation index)
               (push (cons relation index) table)
               t)))
      (dolist (pattern patterns)
        (when (consp pattern)
          (loop for argument in (rest pattern)
                for index from 0
                when (lp:logic-variable-p argument)
                  do (open-position (first pattern) index))))
      (loop for changed = nil
            do (dolist (rule rules)
                 (let ((head (rule-head rule)))
                   (loop for argument in (lp:atom-args head)
                         for index from 0
                         when (and (lp:logic-variable-p argument)
                                   (constraint-variable-candidate-p argument rule table)
                                   (open-position (lp:atom-relation head) index))
                           do (setf changed t))))
            while changed))
    table))

(defun open-positions (rules facts)
  "The open argument positions of the relations of RULES (rule forms or rules) and FACTS (fact forms or
constrained facts): ((relation index...) ...), relations by LOGIC-PROTOCOL:TERM<, indexes ascending."
  (let ((table (open-position-table (mapcar #'parse-rule rules) (mapcar #'fact-pattern facts)))
        (result '()))
    (loop for (relation . index) in table
          do (push index (cdr (or (assoc relation result :test #'equal)
                                  (first (push (list relation) result))))))
    (sort (loop for (relation . indexes) in result
                collect (cons relation (sort indexes #'<)))
          #'lp:term< :key #'first)))

(defun recursive-components (rules)
  "The recursive components of the relation graph of RULES (an edge from the relation of every body atom,
negated or not, to the relation of the head): the strongly connected components that have an edge inside, each
a list of relations."
  (let ((edges '())
        (relations '())
        (components '()))
    (dolist (rule rules)
      (let ((to (lp:atom-relation (rule-head rule))))
        (pushnew to relations :test #'equal)
        (dolist (literal (rule-body rule))
          (let ((atom (cond ((negated-literal-p literal) (second literal))
                            ((positive-atom-p literal) literal))))
            (when atom
              (pushnew (lp:atom-relation atom) relations :test #'equal)
              (pushnew (cons (lp:atom-relation atom) to) edges :test #'equal))))))
    (labels ((reachable (from)
               ;; the relations a path of at least one edge leads to from FROM
               (let ((seen '())
                     (agenda (list from)))
                 (loop while agenda
                       do (let ((node (pop agenda)))
                            (loop for (source . target) in edges
                                  when (and (equal source node) (not (member target seen :test #'equal)))
                                    do (push target seen)
                                       (push target agenda))))
                 seen)))
      (let ((reach (loop for relation in relations collect (cons relation (reachable relation)))))
        (dolist (relation relations)
          (let ((mine (cdr (assoc relation reach :test #'equal))))
            (when (and (member relation mine :test #'equal)
                       (notany (lambda (component) (member relation component :test #'equal)) components))
              (push (remove-if-not (lambda (other)
                                     (member relation (cdr (assoc other reach :test #'equal)) :test #'equal))
                                   mine)
                    components))))))
    components))

(defun budgeted-relations (rules table)
  "The relations of the recursive components of RULES that have a position in TABLE, the open positions: every
relation of such a component, by TERM<."
  (sort (loop for component in (recursive-components rules)
              when (some (lambda (relation) (member relation table :key #'car :test #'equal)) component)
                append component)
        #'lp:term<))

(defun check-termination (rules &key facts)
  ":STATIC when no relation of a recursive component has an open position; else :BUDGET and, as the second
value, the budgeted relations by TERM<."
  (let* ((rules (mapcar #'parse-rule rules))
         (budgeted (budgeted-relations rules (open-position-table rules (mapcar #'fact-pattern facts)))))
    (if budgeted
        (values :budget budgeted)
        (values :static nil))))
