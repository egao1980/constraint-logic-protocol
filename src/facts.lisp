(in-package #:constraint-logic-protocol)

;;; Constrained facts: a pattern and a list of constraints over its variables. Immutable data.

(defstruct (constrained-fact (:constructor make-constrained-fact (pattern constraints))
                             (:copier nil)
                             (:predicate nil))
  "A pattern (an atom whose arguments are constants and variables) and a list of constraints.
MAKE-CONSTRAINED-FACT checks nothing and asks no store: it is for backends and tests."
  (pattern nil :read-only t)
  (constraints nil :read-only t))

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

(defun canonical-fact (pattern constraints &key store budget)
  "The canonical constrained fact of PATTERN under CONSTRAINTS, and :FACT; or NIL and :INFEASIBLE or :BUDGET."
  (let ((pattern (lp:exact-form pattern))
        (constraints (lp:exact-form constraints)))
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

(defun fact-bounds (fact expression &key store budget)
  "The least and the greatest value of the linear EXPRESSION over FACT's variables (NIL for a side that is not
bounded), and the status :BOUNDS or :BUDGET."
  (store-bounds (or store (default-store))
                (constrained-fact-constraints fact)
                (lp:exact-form expression)
                :budget budget))

(defun fact-sample (fact &key store budget)
  "One ground atom of FACT and :SAMPLE; or NIL and :BUDGET."
  (let ((pattern (constrained-fact-pattern fact))
        (variables (constrained-fact-variables fact)))
    (if (null variables)
        (values pattern :sample)
        (multiple-value-bind (point status)
            (store-sample (or store (default-store)) (constrained-fact-constraints fact) :budget budget)
          (if (eq status :sample)
              ;; a variable the constraints do not mention may be any number
              (values (sublis (loop for variable in variables
                                    collect (cons variable (or (cdr (assoc variable point)) 0)))
                              pattern)
                      :sample)
              (values nil status))))))
