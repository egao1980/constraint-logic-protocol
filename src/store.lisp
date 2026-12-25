(in-package #:constraint-logic-protocol)

;;; The constraint store: every question about numbers goes through these generic functions.

(defvar *constraint-store* nil
  "The default store, NIL until bound. See DEFAULT-STORE.")

(defvar *store-budget* 100000
  "The budget of a store made without one: a finite integer. The number is the implementation's.")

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

(define-stub make-store (&key backend budget)
  "A LINEAR-STORE on BACKEND (NIL: the default optimize backend when asked) with BUDGET (NIL: *STORE-BUDGET*).")

(define-stub default-store ()
  "*CONSTRAINT-STORE*, or a fresh (MAKE-STORE) when it is NIL.")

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

(macrolet ((stub (name lambda-list)
             `(defmethod ,name ,lambda-list
                (declare (ignorable ,@(loop for x in lambda-list
                                            unless (member x lambda-list-keywords)
                                              collect (if (consp x) (first x) x))))
                (error "constraint-logic-protocol: not implemented: ~(~A~)" ',name))))
  (stub store-satisfiable-p ((store linear-store) constraints &key budget))
  (stub store-entails-p ((store linear-store) constraints constraint &key budget))
  (stub store-project ((store linear-store) constraints variables &key budget))
  (stub store-subsumes-p ((store linear-store) general specific &key budget))
  (stub store-bounds ((store linear-store) constraints expression &key budget))
  (stub store-sample ((store linear-store) constraints &key budget))
  (stub store-core ((store linear-store) constraints &key budget)))
