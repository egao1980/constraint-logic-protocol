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
  (loop for constraint in projected
        when (and (eq (first constraint) '=) (not (bound-constraint-p constraint)))
          append (multiple-value-bind (terms constant) (row-terms constraint)
                   (let* ((terms (sort (copy-list terms) #'<
                                       :key (lambda (term) (position (car term) variables))))
                          (pivot (first terms)))
                     (and pivot
                          (list (list* (car pivot)
                                       (loop for (variable . coefficient) in (rest terms)
                                             collect (cons variable (- (/ coefficient (cdr pivot)))))
                                       (/ constant (cdr pivot)))))))))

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

(defun reduced-fact (pattern constraints store budget)
  "The canonical fact of PATTERN under CONSTRAINTS, whose integer variables are all in PATTERN and have the bounds
they take among CONSTRAINTS. Values as of CANONICAL-FACT."
  ;; Project, replace the variables the projection fixes or makes equal to an earlier one, and project again
  ;; until nothing changes. Each round takes at least one variable out of the pattern.
  (loop
    (let ((variables (form-variables pattern)))
      (multiple-value-bind (projected status)
          (store-project store constraints variables :budget budget)
        (unless (eq status :projected)
          (return (values nil status)))
        (let* ((relations (remove-if #'kind-declaration-p projected))
               (replacements (or (fixed-variables relations)
                                 (equal-variables relations variables))))
          (when (null replacements)
            (return (values (make-constrained-fact pattern projected) :fact)))
          (setf pattern (sublis replacements pattern)
                constraints (sublis replacements projected)))))))

(defun with-attained-bounds (fact bounds)
  "FACT, a value of REDUCED-FACT, with those of BOUNDS on its integer variables written in full: a projection leaves
out a bound that other rows imply."
  (let* ((constraints (constrained-fact-constraints fact))
         (declarations (remove-if-not #'kind-declaration-p constraints)))
    (make-constrained-fact
     (constrained-fact-pattern fact)
     (append declarations
             (loop for variable in (constrained-fact-variables fact)
                   append (remove variable
                                  (if (find variable declarations :key #'second)
                                      bounds
                                      (remove-if-not #'bound-constraint-p constraints))
                                  :key #'second :test-not #'eq))
             (remove-if (lambda (constraint)
                          (or (kind-declaration-p constraint) (bound-constraint-p constraint)))
                        constraints)))))

(defun reduced-integer-fact (pattern constraints store budget)
  "The canonical fact of PATTERN under CONSTRAINTS, which declare a variable an integer. Values as of
CANONICAL-FACT. It asks at most one integer search, and two for each variable of PATTERN."
  ;; emptiness comes first: a set with no integer point is infeasible also when its elimination is refused
  (multiple-value-bind (satisfiable-p decided-p) (store-satisfiable-p store constraints :budget budget)
    (cond ((not decided-p) (return-from reduced-integer-fact (values nil :budget)))
          ((not satisfiable-p) (return-from reduced-integer-fact (values nil :infeasible)))))
  (let ((variables (form-variables pattern)))
    (multiple-value-bind (projected status) (store-project store constraints variables :budget budget)
      (if (eq status :projected)
          ;; The projection is that of the relaxation. The bounds are searched over CONSTRAINTS as given: the
          ;; least and the greatest value each variable takes at an integer point.
          (let ((bounds (loop for variable in variables
                              append (multiple-value-bind (lower upper status)
                                         (store-bounds store constraints variable :budget budget)
                                       (unless (eq status :bounds)
                                         (return-from reduced-integer-fact (values nil status)))
                                       (append (and lower (list (list '>= variable lower)))
                                               (and upper (list (list '<= variable upper))))))))
            (multiple-value-bind (fact status) (reduced-fact pattern (append projected bounds) store budget)
              (values (and fact (with-attained-bounds fact bounds)) status)))
          (values nil status)))))

(defun canonical-checked-fact (pattern constraints store budget)
  "CANONICAL-FACT of PATTERN under CONSTRAINTS that were checked (CHECK-CONSTRAINTS) and are read exactly."
  (let ((pattern (lp:exact-form pattern)))
    (multiple-value-bind (open refuted-p) (settle-constraints constraints)
      (cond (refuted-p (values nil :infeasible))
            ;; no constraint: canonical as it is, and no store is asked
            ((null open) (values (make-constrained-fact pattern '()) :fact))
            ((some #'kind-declaration-p open)
             ;; CONSTRAINTS and not OPEN: a refusal carries them as given
             (reduced-integer-fact pattern constraints (or store (default-store)) budget))
            (t (reduced-fact pattern open (or store (default-store)) budget))))))

(defun canonical-fact (pattern constraints &key store budget)
  "The canonical constrained fact of PATTERN under CONSTRAINTS, and :FACT; or NIL and :INFEASIBLE or :BUDGET.
CONSTRAINTS are checked as those of a rule: CONSTRAINT-LOGIC-SYNTAX-ERROR (:MALFORMED with CONSTRAINTS as given,
:NON-LINEAR with the constraint) and CONSTRAINT-LOGIC-UNSUPPORTED (:STRICT-INEQUALITY with the constraint;
:INTEGER-ELIMINATION with CONSTRAINTS, when an integer variable that is not in PATTERN cannot be eliminated
exactly). Two variables that are equal at every integer point but not in the relaxation are not merged. The
canonical form of a canonical fact is itself when its searches end; with an integer variable that has no bound it
may be :BUDGET."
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
  "Is every ground atom of the canonical fact SPECIFIC one of GENERAL? Second value: whether it was decided. An
integer variable of GENERAL must fall on an integer or on a variable that SPECIFIC declares, or makes by an
equality, an integer. True is always right. With integer variables NIL may be the answer for two facts with the
same ground atoms: when a real variable of SPECIFIC takes only integers for another reason, or when SPECIFIC has
two variables that are equal at every integer point only."
  (multiple-value-bind (bindings instance-p)
      (match-patterns (lp:exact-form (constrained-fact-pattern general))
                      (lp:exact-form (constrained-fact-pattern specific)))
    (multiple-value-bind (constraints refuted-p)
        (settle-constraints (sublis bindings (lp:exact-form (constrained-fact-constraints general))))
      (cond ((not instance-p) (values nil t))
            ;; a variable of GENERAL that stands for a number is a symbol or a string in SPECIFIC, or one that
            ;; stands for an integer is another number
            (refuted-p (values nil t))
            ;; a fact without constraints covers every instance of its pattern, and no store is asked
            ((null constraints) (values t t))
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
  (multiple-value-bind (constraints refuted-p) (settle-constraints (checked-fact-constraints fact))
    (let ((expression (check-expression expression (constrained-fact-variables fact))))
      (if refuted-p
          ;; a constant that is not a number where a number is needed, or not of its kind: the fact stands for
          ;; no ground atom
          (values nil nil :infeasible)
          (store-bounds (or store (default-store)) constraints expression :budget budget)))))

(defun fact-optimum (fact sense expression &key store budget soft levels)
  "The optimize-protocol solution of minimising or maximising (SENSE: :MINIMIZE or :MAXIMIZE) the linear
EXPRESSION over FACT's variables, as the backend gave it: :OPTIMAL, :FEASIBLE with a bound when the search was
stopped with a point, :INFEASIBLE, :UNBOUNDED or :BUDGET. SOFT constraints of LEVELS, as in QUERY-OPTIMA, come
before EXPRESSION. Its variables are named without the question mark, as of STORE-OPTIMIZE, and the names that
cannot be used there (?NIL, an uninterned variable, for judging ??NAME) cannot be used here. FACT and EXPRESSION
are checked as FACT-BOUNDS checks them, SOFT and LEVELS as QUERY-OPTIMA does."
  (check-type sense (member :minimize :maximize))
  (multiple-value-bind (constraints refuted-p) (settle-constraints (checked-fact-constraints fact))
    (let* ((variables (constrained-fact-variables fact))
           (expression (check-expression expression variables)))
      (store-solve (or store (default-store))
                   ;; A constraint over what is no number cannot be handed to a store. In its place a kind that does
                   ;; not hold: the store decides it on reading, as :INFEASIBLE.
                   (if refuted-p (list '(:integer 1/2)) constraints)
                   (list sense expression)
                   :soft (check-soft soft levels variables) :levels levels :budget budget))))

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
          (multiple-value-bind (constraints refuted-p) (settle-constraints (checked-fact-constraints fact))
            (cond (refuted-p (values nil :infeasible))
                  ((null constraints) (values (instance '()) :sample))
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
