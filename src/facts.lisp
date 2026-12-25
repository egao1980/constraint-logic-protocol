(in-package #:constraint-logic-protocol)

;;; Constrained facts: a pattern and a list of constraints over its variables. Immutable data.

(defstruct (constrained-fact (:constructor make-constrained-fact (pattern constraints))
                             (:copier nil)
                             (:predicate nil))
  "A pattern (an atom whose arguments are constants and variables) and a list of constraints.
MAKE-CONSTRAINED-FACT checks nothing and asks no store: it is for backends and tests."
  (pattern nil :read-only t)
  (constraints nil :read-only t))

(setf (documentation 'make-constrained-fact 'function)
      "The constrained fact of PATTERN and CONSTRAINTS as they are: no check, no store. For backends and tests;
CANONICAL-FACT makes the canonical one."
      (documentation 'constrained-fact-pattern 'function)
      "The pattern of FACT: an atom whose arguments are constants and variables."
      (documentation 'constrained-fact-constraints 'function)
      "The constraints of FACT, a list, over the variables of its pattern.")

(defmethod print-object ((fact constrained-fact) stream)
  (print-unreadable-object (fact stream :type t)
    (format stream "~S~@[ where ~{~S~^ ~}~]"
            (constrained-fact-pattern fact) (constrained-fact-constraints fact))))

(defun constrained-fact-variables (fact)
  "The variables of FACT's pattern, by first occurrence."
  (form-variables (constrained-fact-pattern fact)))

(defun constrained-fact-ground-p (fact)
  "True when FACT's pattern has no variable."
  (null (constrained-fact-variables fact)))

(defun renamed-fact (fact)
  "The pattern and the constraints of FACT with the variables renamed ?0 ?1 ... by first occurrence, the
pattern first."
  (let* ((pattern (constrained-fact-pattern fact))
         (constraints (constrained-fact-constraints fact))
         (renaming (canonical-names (form-variables (list pattern constraints)))))
    (values (sublis renaming pattern) (sublis renaming constraints))))

(defun constrained-fact= (a b)
  "True when A and B are the same fact up to the names of their variables."
  (multiple-value-bind (pattern-a constraints-a) (renamed-fact a)
    (multiple-value-bind (pattern-b constraints-b) (renamed-fact b)
      (and (equal pattern-a pattern-b)
           (equal constraints-a constraints-b)))))

(defun fact-key (fact)
  "A key for EQUAL tables: two facts are CONSTRAINED-FACT= exactly when their keys are EQUAL."
  (multiple-value-call #'cons (renamed-fact fact)))

(defun fact-table (facts)
  "A table with the FACT-KEY of each of FACTS."
  (let ((table (make-hash-table :test #'equal)))
    (dolist (fact facts table)
      (setf (gethash (fact-key fact) table) t))))

(defun in-fact-table-p (fact table)
  "True when a fact CONSTRAINED-FACT= to FACT is in TABLE, a FACT-TABLE."
  (values (gethash (fact-key fact) table)))

(defun new-facts (facts table)
  "Those of FACTS that are not in TABLE, a FACT-TABLE, each once and in order. They are added to TABLE."
  (loop for fact in facts
        for key = (fact-key fact)
        unless (gethash key table)
          collect fact
          and do (setf (gethash key table) t)))

(defun constrained-fact< (a b)
  "A total order on constrained facts that does not depend on the names of the variables."
  (multiple-value-bind (pattern-a constraints-a) (renamed-fact a)
    (multiple-value-bind (pattern-b constraints-b) (renamed-fact b)
      (cond ((lp:fact< pattern-a pattern-b) t)
            ((lp:fact< pattern-b pattern-a) nil)
            (t (and (form< constraints-a constraints-b) t))))))

(defun bound-constraint-p (constraint)
  "True when CONSTRAINT is a written bound, (>= v L) or (<= v U)."
  (and (member (first constraint) '(>= <=))
       (lp:logic-variable-p (second constraint))
       (rationalp (third constraint))))

(defun fixed-variables (projected)
  "((variable . number) ...) for the variables whose two written bounds in PROJECTED are equal."
  (loop for (constraint . more) on projected
        while (bound-constraint-p constraint)
        when (and (eq (first constraint) '>=)
                  (find-if (lambda (other)
                             (and (bound-constraint-p other)
                                  (eq (first other) '<=)
                                  (eq (second other) (second constraint))
                                  (= (third other) (third constraint))))
                           more))
          collect (cons (second constraint) (third constraint))))

(defun equality-row-solutions (projected variables)
  "What the equality rows of PROJECTED say about VARIABLES: ((variable terms . constant) ...), each row solved for
its first variable in the order of VARIABLES, TERMS the ((variable . coefficient) ...) of the others in that
order."
  (flet ((position-of (term) (position (car term) variables)))
    (loop for constraint in projected
          when (and (eq (first constraint) '=) (not (bound-constraint-p constraint)))
            append (multiple-value-bind (left-terms left-constant) (op:linear-form (second constraint))
                     (multiple-value-bind (right-terms right-constant) (op:linear-form (third constraint))
                       ;; left - right = 0, as one list of terms without the zero ones
                       (let* ((terms (loop for variable in variables
                                           for coefficient = (- (or (cdr (assoc variable left-terms)) 0)
                                                                (or (cdr (assoc variable right-terms)) 0))
                                           unless (zerop coefficient)
                                             collect (cons variable coefficient)))
                              (terms (sort terms #'< :key #'position-of))
                              (pivot (first terms)))
                         (and pivot
                              (list (list* (car pivot)
                                           (loop for (variable . coefficient) in (rest terms)
                                                 collect (cons variable (- (/ coefficient (cdr pivot)))))
                                           (/ (- right-constant left-constant) (cdr pivot)))))))))))

(defun equal-variables (projected variables)
  "((later . earlier) ...) for the VARIABLES that the equality rows of PROJECTED make always equal to an earlier
one, and ((variable . number) ...) for those a row fixes. The rows of a projection are in reduced form: each is
solved for its first variable, which no other row mentions, so two variables are always equal exactly when they
are the same expression of the others."
  (let ((solutions (equality-row-solutions projected variables))
        (seen '())
        (replacements '()))
    (dolist (variable variables (nreverse replacements))
      (let* ((expression (or (cdr (assoc variable solutions))
                             (cons (list (cons variable 1)) 0)))
             (same (find expression seen :key #'cdr :test #'equal)))
        (cond ((null (car expression)) (push (cons variable (cdr expression)) replacements))
              (same (push (cons variable (car same)) replacements))
              (t (push (cons variable expression) seen)))))))

(defun canonical-checked-fact (pattern constraints store budget)
  "CANONICAL-FACT of PATTERN under CONSTRAINTS that were checked (CHECK-CONSTRAINTS) and are read exactly."
  (let ((pattern (lp:exact-form pattern)))
    (cond ((null constraints)
           ;; no constraint: canonical as it is, and no store is asked
           (values (make-constrained-fact pattern '()) :fact))
          ((some #'constraint-over-non-number-p constraints)
           (values nil :infeasible))
          (t
           (let ((store (or store (default-store))))
             ;; Project, replace the variables the projection fixes or makes equal to an earlier one, and project
             ;; again until nothing changes. Each round takes at least one variable out of the pattern.
             (loop
               (let ((variables (form-variables pattern)))
                 (multiple-value-bind (projected status)
                     (store-project store constraints variables :budget budget)
                   (unless (eq status :projected)
                     (return (values nil status)))
                   (let ((replacements (or (fixed-variables projected)
                                           (equal-variables projected variables))))
                     (when (null replacements)
                       (return (values (make-constrained-fact pattern projected) :fact)))
                     (setf pattern (sublis replacements pattern)
                           constraints (sublis replacements projected)))))))))))

(defun canonical-fact (pattern constraints &key store budget)
  "The canonical constrained fact of PATTERN under CONSTRAINTS, and :FACT; or NIL and :INFEASIBLE or :BUDGET.
CONSTRAINTS are checked as those of a rule: CONSTRAINT-LOGIC-SYNTAX-ERROR (:MALFORMED with CONSTRAINTS as given,
:NON-LINEAR with the constraint) and CONSTRAINT-LOGIC-UNSUPPORTED (:STRICT-INEQUALITY with the constraint)."
  (canonical-checked-fact pattern (check-constraints constraints constraints) store budget))

(defun match-patterns (general specific)
  "Is the atom SPECIFIC an instance of the atom GENERAL? The replacement ((variable . term) ...) of GENERAL's
variables by variables and numbers of SPECIFIC, and T; or NIL, NIL. A variable stands for a number, so it is
not replaced by a symbol, a string or a keyword."
  (let ((bindings '()))
    (if (and (equal (lp:atom-relation general) (lp:atom-relation specific))
             (= (length (lp:atom-args general)) (length (lp:atom-args specific)))
             (loop for g in (lp:atom-args general)
                   for s in (lp:atom-args specific)
                   always (if (lp:logic-variable-p g)
                              (let ((bound (assoc g bindings)))
                                (cond (bound (equal (cdr bound) s))
                                      ((or (lp:logic-variable-p s) (rationalp s))
                                       (push (cons g s) bindings)))) 
                              (equal g s))))
        (values (nreverse bindings) t)
        (values nil nil))))

(defun fact-covers-p (general specific &key store budget)
  "Is every ground atom of the canonical fact SPECIFIC one of GENERAL? Second value: whether it was decided."
  (multiple-value-bind (bindings instance-p)
      (match-patterns (lp:exact-form (constrained-fact-pattern general))
                      (lp:exact-form (constrained-fact-pattern specific)))
    (let ((constraints (sublis bindings (lp:exact-form (constrained-fact-constraints general)))))
      (cond ((not instance-p) (values nil t))
            ;; a fact without constraints covers every instance of its pattern, and no store is asked
            ((null constraints) (values t t))
            ;; a variable of GENERAL that stands for a number is a symbol or a string in SPECIFIC
            ((some #'constraint-over-non-number-p constraints) (values nil t))
            (t (store-subsumes-p (or store (default-store))
                                 constraints
                                 (lp:exact-form (constrained-fact-constraints specific))
                                 :budget budget))))))

(defun checked-fact-constraints (fact)
  "The constraints of FACT, checked as those of a rule and read exactly: MAKE-CONSTRAINED-FACT checks nothing. A
:MALFORMED error carries the list of constraints."
  (let ((constraints (constrained-fact-constraints fact)))
    (check-constraints constraints constraints)))

(defun fact-bounds (fact expression &key store budget)
  "The least and the greatest value of the linear EXPRESSION over FACT's variables (NIL for a side that is not
bounded), and the status :BOUNDS or :BUDGET; NIL, NIL and :INFEASIBLE for a fact that cannot hold. The
constraints of FACT are checked as those of a rule. EXPRESSION must be linear over the variables of FACT's
pattern and numbers: else CONSTRAINT-LOGIC-SYNTAX-ERROR with EXPRESSION, :NON-LINEAR, or :MALFORMED for a dotted
list."
  (let ((constraints (checked-fact-constraints fact))
        (expression (check-expression expression (constrained-fact-variables fact))))
    (if (some #'constraint-over-non-number-p constraints)
        ;; a constant that is not a number where a number is needed: the fact stands for no ground atom
        (values nil nil :infeasible)
        (store-bounds (or store (default-store)) constraints expression :budget budget))))

(defun fact-sample (fact &key store budget)
  "One ground atom of FACT and :SAMPLE; or NIL and :BUDGET, or NIL and :INFEASIBLE for a fact that cannot hold.
A variable that no constraint mentions is 0, and a fact without constraints asks no store. The constraints of
a fact with variables are checked as those of a rule."
  (let ((pattern (constrained-fact-pattern fact))
        (variables (constrained-fact-variables fact)))
    (flet ((instance (point)
             ;; a variable the constraints do not mention may be any number
             (sublis (loop for variable in variables
                           collect (cons variable (or (cdr (assoc variable point)) 0)))
                     pattern)))
      (if (null variables)
          (values pattern :sample)
          (let ((constraints (checked-fact-constraints fact)))
            (cond ((null constraints)
                   (values (instance '()) :sample))
                  ((some #'constraint-over-non-number-p constraints)
                   (values nil :infeasible))
                  (t
                   (multiple-value-bind (point status)
                       (store-sample (or store (default-store)) constraints :budget budget)
                     (if (eq status :sample)
                         (values (instance point) :sample)
                         (values nil status))))))))))

(defun fact-size (fact)
  "The size of the numbers of FACT: the largest INTEGER-LENGTH over the numerators and the denominators of the
numbers in its pattern and in its constraints, coefficients included; 0 for a fact with no number. It is what
*CONSTRAINT-LOGIC-SIZE-LIMIT* limits."
  (let ((size 0))
    (labels ((walk (form)
               (cond ((consp form) (walk (car form)) (walk (cdr form)))
                     ((realp form)
                      (let ((number (rational form)))
                        (setf size (max size
                                        (integer-length (numerator number))
                                        (integer-length (denominator number)))))))))
      (walk (constrained-fact-pattern fact))
      (walk (constrained-fact-constraints fact)))
    size))
