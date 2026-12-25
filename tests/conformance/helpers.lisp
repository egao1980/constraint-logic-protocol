(in-package #:constraint-logic-protocol/conformance)

;;; The backend under test, and what the suite's tests share.

(defvar *backend* nil
  "The constraint-logic backend under test. RUN-CONFORMANCE binds it.")

(defvar *sink* nil
  "Where a test puts a value it does not need, so that the call cannot be optimised away.")

(defun run-conformance (backend)
  "Run the conformance suite on BACKEND. True when every test passed."
  (let ((*backend* backend))
    (and (rove:run-suite '#:constraint-logic-protocol/conformance) t)))

(defun exact-store (&optional budget)
  "A store on a fresh exact simplex backend."
  (if budget
      (make-store :backend (make-instance 'simplex:simplex-backend) :budget budget)
      (make-store :backend (make-instance 'simplex:simplex-backend))))

(defun program (&rest keys &key (store (exact-store)) &allow-other-keys)
  "MAKE-PROGRAM on the backend under test, on an exact store unless KEYS say otherwise."
  (apply #'make-program :backend *backend* :store store keys))

(defun fact (pattern &rest constraints)
  (make-constrained-fact pattern constraints))

(defun fact-form (fact)
  "(pattern constraint...) of FACT."
  (cons (constrained-fact-pattern fact) (constrained-fact-constraints fact)))

(defun fact-forms (facts)
  (mapcar #'fact-form facts))

(defun same-facts-p (facts expected)
  "True when FACTS and EXPECTED are the same set of constrained facts up to the names of their variables."
  (and (= (length facts) (length expected))
       (every (lambda (f) (member f expected :test #'constrained-fact=)) facts)
       (every (lambda (f) (member f facts :test #'constrained-fact=)) expected)))

(defun patterns (program &optional relation)
  "The patterns of PROGRAM's facts, in model order."
  (mapcar #'constrained-fact-pattern
          (if relation (program-facts program :relation relation) (program-facts program))))

(defun sorted-p (facts)
  (loop for (a b) on facts while b always (constrained-fact< a b)))

(defun covers-p (general specific)
  "FACT-COVERS-P on a store of the suite's own; the answer must be decided."
  (multiple-value-bind (covers decided) (fact-covers-p general specific :store (exact-store))
    (assert decided)
    covers))

(defun no-fact-covers-another-p (program)
  (let ((facts (program-facts program)))
    (loop for a in facts
          always (loop for b in facts
                       always (or (eq a b) (not (covers-p a b)))))))

(defun covered-by-model-p (program fact)
  (some (lambda (m) (covers-p m fact)) (program-facts program)))

;;; The plain-Datalog oracle

(defun oracle-facts (rules facts)
  "The facts logic-backend-datalog derives, sorted by LOGIC-PROTOCOL:FACT<."
  (lp:program-facts (lp:make-program :backend (datalog:make-datalog-backend) :rules rules :facts facts)))

(defun oracle-holds (rules facts)
  "A function of a ground atom: whether logic-backend-datalog derives it."
  (let ((table (make-hash-table :test #'equal)))
    (dolist (f (oracle-facts rules facts))
      (setf (gethash f table) t))
    (lambda (atom) (and (gethash atom table) t))))

(defun numbers (from to)
  (loop for i from from to to collect i))

(defun number-facts (from to)
  "(num i) for the grid, for the grounded version of a constrained program."
  (loop for i from from to to collect (list 'num i)))

(defun sum-facts (from to)
  "(sum a b a+b) for every a and b of the grid."
  (loop for a from from to to
        append (loop for b from from to to collect (list 'sum a b (+ a b)))))

;;; Budgets

(defun call-with-budget-handler (thunk &rest allowances)
  "Call THUNK. Each CONSTRAINT-LOGIC-BUDGET-EXCEEDED is recorded as (reason budget); the first ones are
answered with STORE-VALUE and the ALLOWANCES in order, the later ones are declined. The values are the values
of THUNK as a list, and the records in the order of signalling."
  (let ((signals '()))
    (let ((values (multiple-value-list
                   (handler-bind ((constraint-logic-budget-exceeded
                                    (lambda (c)
                                      (push (list (constraint-logic-budget-exceeded-reason c)
                                                  (constraint-logic-budget-exceeded-budget c))
                                            signals)
                                      (when allowances
                                        (store-value (pop allowances) c)))))
                     (funcall thunk)))))
      (values values (reverse signals)))))

(defmacro with-budget-handler ((&rest allowances) &body body)
  "The first value of BODY and the list of the budget signals; see CALL-WITH-BUDGET-HANDLER."
  `(multiple-value-bind (values signals) (call-with-budget-handler (lambda () ,@body) ,@allowances)
     (values (first values) signals values)))

;;; A store that counts

(defclass counting-store (store)
  ((inner :initarg :inner :reader counting-store-inner)
   (calls :initform 0 :accessor counting-store-calls)
   (budget :initarg :budget :initform nil :accessor counting-store-budget))
  (:documentation "A store that hands every question to INNER and counts them. Its budget, when not NIL, is the
budget of a question asked without one, and can be set between questions."))

(defun make-counting-store (&key (inner (exact-store)) budget)
  (make-instance 'counting-store :inner inner :budget budget))

(defmethod store-backend ((store counting-store))
  (store-backend (counting-store-inner store)))

(defmethod store-budget ((store counting-store))
  (or (counting-store-budget store) (store-budget (counting-store-inner store))))

(defun counted (store budget)
  "Count one question; the :budget to ask INNER with."
  (incf (counting-store-calls store))
  (or budget (store-budget store)))

(defmethod store-satisfiable-p ((store counting-store) constraints &key budget)
  (store-satisfiable-p (counting-store-inner store) constraints :budget (counted store budget)))

(defmethod store-entails-p ((store counting-store) constraints constraint &key budget)
  (store-entails-p (counting-store-inner store) constraints constraint :budget (counted store budget)))

(defmethod store-project ((store counting-store) constraints variables &key budget)
  (store-project (counting-store-inner store) constraints variables :budget (counted store budget)))

(defmethod store-subsumes-p ((store counting-store) general specific &key budget)
  (store-subsumes-p (counting-store-inner store) general specific :budget (counted store budget)))

(defmethod store-bounds ((store counting-store) constraints expression &key budget)
  (store-bounds (counting-store-inner store) constraints expression :budget (counted store budget)))

(defmethod store-sample ((store counting-store) constraints &key budget)
  (store-sample (counting-store-inner store) constraints :budget (counted store budget)))

(defmethod store-core ((store counting-store) constraints &key budget)
  (store-core (counting-store-inner store) constraints :budget (counted store budget)))

;;; A generator of plain-Datalog programs

(defun make-random (seed)
  "A function of N that returns the next number below N of a fixed sequence that depends on SEED only."
  (let ((state (mod (+ (* seed 7919) 104729) 2147483648)))
    (lambda (n)
      (setf state (mod (+ (* state 1103515245) 12345) 2147483648))
      (mod (floor state 65536) n))))

(defun pick (random list)
  (nth (funcall random (length list)) list))

(defparameter *generated-domain* '(0 1 2 3 a b))

(defparameter *generated-derived* '((p0 . 2) (p1 . 1) (p2 . 2) (p3 . 1))
  "The derived relations and their arities. A rule of one uses, positively, the base relations and the
derived ones up to itself, and negates only the base relations and the derived ones below it.")

(defun generated-facts (random)
  (remove-duplicates
   (append (loop repeat (+ 3 (funcall random 6))
                 collect (list 'e (pick random *generated-domain*) (pick random *generated-domain*)))
           (loop repeat (+ 1 (funcall random 4))
                 collect (list 'v (pick random *generated-domain*))))
   :test #'equal))

(defun generated-atom (random relations variables)
  (destructuring-bind (name . arity) (pick random relations)
    (cons name (loop repeat arity
                     collect (if (zerop (funcall random 6))
                                 (pick random *generated-domain*)
                                 (pick random variables))))))

(defun atom-variables (atoms)
  "The variables of ATOMS, each once."
  (remove-duplicates (loop for atom in atoms append (lp:atom-variables atom)) :from-end t))

(defun generated-rule (random index)
  "A safe rule for the INDEX-th derived relation."
  (let* ((base '((e . 2) (v . 1)))
         (positive (append base (subseq *generated-derived* 0 (1+ index))))
         (negative (append base (subseq *generated-derived* 0 index)))
         (pool '(?x ?y ?z))
         ;; the first atom is a base atom with variables only, so that there is always a variable
         (body (cons (list 'e (pick random pool) (pick random pool))
                     (loop repeat (funcall random 3) collect (generated-atom random positive pool))))
         (bound (atom-variables body))
         (head (destructuring-bind (name . arity) (nth index *generated-derived*)
                 (cons name (loop repeat arity collect (pick random bound)))))
         (negated (when (zerop (funcall random 3))
                    (list (list 'not (generated-atom random negative bound)))))
         (builtin (when (zerop (funcall random 3))
                    (list (list (pick random '(< <= /= = >= >))
                                (pick random bound)
                                (if (zerop (funcall random 2)) (pick random bound) (pick random '(0 1 2 a))))))))
    `(rule ,head :- ,@body ,@negated ,@builtin)))

(defun generated-program (seed)
  "Rules and facts of a stratified plain-Datalog program with recursion, negation and built-ins."
  (let ((random (make-random seed)))
    (values (loop for index from 0 below (length *generated-derived*)
                  append (loop repeat (+ 1 (funcall random 2)) collect (generated-rule random index)))
            (generated-facts random))))

;;; Replaying a proof step

(defun substitute-terms (alist form)
  (sublis alist form :test #'equal))

(defun positive-atoms (rule)
  "The positive body atoms of RULE, in order."
  (remove-if (lambda (literal)
               (or (eq (first literal) 'not) (lp:builtin-literal-p literal)))
             (rule-body rule)))

(defun step-fact (proof)
  "What the step of PROOF derives, computed from its rule, bindings, constraints and the facts of its
premises: the canonical fact and the status. A premise's variables are renamed apart and tied to the body
atom's arguments by equalities."
  (let* ((rule (proof-rule proof))
         (bindings (proof-bindings proof))
         (constraints (copy-list (proof-constraints proof)))
         (counter 0))
    (loop for atom in (substitute-terms bindings (positive-atoms rule))
          for premise in (proof-premises proof)
          do (let* ((f (proof-fact premise))
                    (renaming (mapcar (lambda (v) (cons v (intern (format nil "?PREMISE-~D" (incf counter)))))
                                      (constrained-fact-variables f)))
                    (pattern (substitute-terms renaming (constrained-fact-pattern f))))
               (setf constraints
                     (append constraints
                             (substitute-terms renaming (constrained-fact-constraints f))
                             (loop for mine in (rest atom)
                                   for theirs in (rest pattern)
                                   unless (equal mine theirs)
                                     collect (list '= mine theirs))))))
    (canonical-fact (substitute-terms bindings (rule-head rule)) constraints :store (exact-store))))
