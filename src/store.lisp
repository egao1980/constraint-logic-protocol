(in-package #:constraint-logic-protocol)

;;; The constraint store: every question about numbers goes through these generic functions.

(defvar *constraint-store* nil
  "The default store, NIL until bound. See DEFAULT-STORE.")

(defvar *store-budget* 1000
  "The budget of a store made without one: a finite integer. It is optimize-protocol's budget, handed to each
operation the store asks: it counts the rows made by pairing in a projection and the steps of each solve. A
question that runs out is undecided, never guessed. A caller with larger problems raises it, here or with
(MAKE-STORE :BUDGET n).")

(defclass store () ()
  (:documentation "Protocol class of constraint stores."))

(defgeneric store-backend (store)
  (:documentation "The optimize-protocol backend of STORE, or NIL: OPTIMIZE-PROTOCOL:*OPTIMIZE-BACKEND* when asked."))

(defgeneric store-budget (store)
  (:documentation "The budget STORE hands to each optimize-protocol operation."))

(defclass linear-store (store)
  ((backend :initarg :backend :initform nil :reader store-backend)
   (budget :initarg :budget :reader store-budget))
  (:documentation "The store of 0.1.0: real variables, on an exact optimize-protocol backend."))

(defun make-store (&key backend budget zero-one-backend)
  "A LINEAR-STORE on BACKEND (NIL: the default optimize backend when asked) with BUDGET (NIL: *STORE-BUDGET*).
ZERO-ONE-BACKEND (CL3, not implemented yet): a second optimize-protocol backend for 0-1 questions."
  (check-type budget (or null (integer 0)))
  (when zero-one-backend
    (error "constraint-logic-protocol: not implemented: ~a" "make-store :zero-one-backend"))
  (make-instance 'linear-store :backend backend :budget (or budget *store-budget*)))

(defun default-store ()
  "*CONSTRAINT-STORE*, or a fresh (MAKE-STORE) when it is NIL."
  (or *constraint-store* (make-store)))

(defgeneric store-satisfiable-p (store constraints &key budget)
  (:documentation "Can CONSTRAINTS hold together? Values: satisfiable-p, decided-p."))

(defgeneric store-entails-p (store constraints constraint &key budget)
  (:documentation "Does every point of CONSTRAINTS satisfy CONSTRAINT? Values: entailed-p, evidence, decided-p."))

(defgeneric store-project (store constraints variables &key budget)
  (:documentation "CONSTRAINTS projected onto VARIABLES, as a canonical constraint list. Values: the constraints,
and :PROJECTED, :INFEASIBLE or :BUDGET."))

(defgeneric store-subsumes-p (store general specific &key budget)
  (:documentation "Does every point of the constraints SPECIFIC satisfy every constraint of GENERAL? Values:
subsumes-p, decided-p."))

(defgeneric store-bounds (store constraints expression &key budget)
  (:documentation "The least and the greatest value of EXPRESSION under CONSTRAINTS. Values: lower, upper, and
:BOUNDS, :INFEASIBLE or :BUDGET."))

(defgeneric store-sample (store constraints &key budget)
  (:documentation "One point of CONSTRAINTS. Values: ((variable . value) ...), and :SAMPLE, :INFEASIBLE or :BUDGET."))

(defgeneric store-core (store constraints &key budget)
  (:documentation "The 0-based positions of an irreducible subset of CONSTRAINTS that cannot hold, in order, and
T; or NIL, NIL."))

(defun store-problem (constraints &rest others)
  "The optimize-protocol problem of CONSTRAINTS as given, so that the id of a row is its 0-based position. Its
variables are those of CONSTRAINTS by first occurrence, then the ones only OTHERS mention: they are free."
  (op:make-problem :variables (form-variables (cons constraints others)) :constraints constraints))

(defun store-options (store budget)
  "The keyword arguments of an optimize-protocol operation asked by STORE: its backend when it has one (else
OPTIMIZE-PROTOCOL:*OPTIMIZE-BACKEND* as it is then) and BUDGET, or the store's own."
  (let ((backend (store-backend store))
        (budget (or budget (store-budget store))))
    (if backend
        (list :backend backend :budget budget)
        (list :budget budget))))

(defmethod store-satisfiable-p ((store linear-store) constraints &key budget)
  (let ((solution (apply #'op:solve (store-problem constraints) (store-options store budget))))
    (ecase (op:solution-status solution)
      ((:optimal :feasible) (values t t))
      (:infeasible (values nil t))
      (:budget (values nil nil)))))

(defmethod store-entails-p ((store linear-store) constraints constraint &key budget)
  (apply #'op:entails-p (store-problem constraints constraint) constraint (store-options store budget)))

(defun written-bounds (variable-specs)
  "The bounds of the variables of a projected problem as constraints: per variable (>= v L), then (<= v U)."
  (loop for spec in variable-specs
        for name = (op:variable-name spec)
        for lower = (op:variable-lower spec)
        for upper = (op:variable-upper spec)
        append (append (and lower (list (list '>= name lower)))
                       (and upper (list (list '<= name upper))))))

(defmethod store-project ((store linear-store) constraints variables &key budget)
  (multiple-value-bind (projected status)
      (apply #'op:project
             ;; VARIABLES are declared first, in the caller's order: it is the order of the result.
             (op:make-problem :variables (form-variables (list variables constraints))
                              :constraints constraints)
             variables (store-options store budget))
    (ecase status
      (:budget (values nil :budget))
      (:infeasible (values (list (list '<= 0 -1)) :infeasible))
      (:projected (values (append (written-bounds (op:problem-variables projected))
                                  (op:problem-constraints projected))
                          :projected)))))

(defmethod store-subsumes-p ((store linear-store) general specific &key budget)
  (let ((problem (store-problem specific general))
        (options (store-options store budget)))
    (dolist (constraint general (values t t))
      (multiple-value-bind (entailed-p evidence decided-p) (apply #'op:entails-p problem constraint options)
        (declare (ignore evidence))
        (cond ((not decided-p) (return (values nil nil)))
              ((not entailed-p) (return (values nil t))))))))

(defmethod store-bounds ((store linear-store) constraints expression &key budget)
  (apply #'op:implied-bounds (store-problem constraints expression) expression (store-options store budget)))

(defmethod store-sample ((store linear-store) constraints &key budget)
  (let ((solution (apply #'op:solve (store-problem constraints) (store-options store budget))))
    (ecase (op:solution-status solution)
      ((:optimal :feasible) (values (op:solution-values solution) :sample))
      (:infeasible (values nil :infeasible))
      (:budget (values nil :budget)))))

(defmethod store-core ((store linear-store) constraints &key budget)
  ;; OPTIMIZE-PROTOCOL:INFEASIBLE-CORE of 0.6.0 has no :BUDGET, so BUDGET is not handed on.
  (declare (ignore budget))
  (let ((backend (store-backend store))
        (problem (store-problem constraints)))
    (multiple-value-bind (positions infeasible-p)
        (if backend
            (op:infeasible-core problem :backend backend)
            (op:infeasible-core problem))
      (values (sort (copy-list positions) #'<) (and infeasible-p t)))))
