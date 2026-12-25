(in-package #:constraint-logic-protocol)

;;; Conditions, and the two functions that go with their restarts.

(define-condition constraint-logic-error (error) ()
  (:documentation "The root of this protocol's errors."))

(define-condition constraint-logic-syntax-error (constraint-logic-error)
  ((form :initarg :form :reader constraint-logic-syntax-error-form)
   (reason :initarg :reason :reader constraint-logic-syntax-error-reason))
  (:documentation "A form that cannot be read. REASON is one of :MALFORMED, :NON-LINEAR, :UNSAFE, :NOT-GROUND,
:INFEASIBLE-FACT.")
  (:report (lambda (condition stream)
             (format stream "constraint-logic-protocol: syntax error (~(~S~)) in ~S"
                     (constraint-logic-syntax-error-reason condition)
                     (constraint-logic-syntax-error-form condition)))))

(define-condition constraint-logic-unsupported (constraint-logic-error)
  ((feature :initarg :feature :reader constraint-logic-unsupported-feature)
   (form :initarg :form :reader constraint-logic-unsupported-form))
  (:documentation "Something 0.1.0 refuses. FEATURE is one of :STRICT-INEQUALITY, :STRING-BUILTINS, :AGGREGATES,
:RULE-KIND, :CONSTRAINT-NEGATION, :CONSTRAINT-BUILTIN.")
  (:report (lambda (condition stream)
             (format stream "constraint-logic-protocol: not supported (~(~S~)): ~S"
                     (constraint-logic-unsupported-feature condition)
                     (constraint-logic-unsupported-form condition)))))

(define-condition constraint-logic-unbounded-recursion (constraint-logic-error)
  ((relations :initarg :relations :reader constraint-logic-unbounded-recursion-relations))
  (:documentation "A program asked to be :STATIC needs a step budget for RELATIONS. Restart CONTINUE.")
  (:report (lambda (condition stream)
             (format stream "constraint-logic-protocol: recursion through open positions of ~S needs a budget"
                     (constraint-logic-unbounded-recursion-relations condition)))))

(define-condition constraint-logic-no-backend (constraint-logic-error) ()
  (:documentation "No :BACKEND was given and *CONSTRAINT-LOGIC-BACKEND* is NIL. Restart USE-BACKEND.")
  (:report "constraint-logic-protocol: no backend (load constraint-logic-backend-datalog, or pass :backend)"))

(define-condition constraint-logic-budget-exceeded (condition)
  ((reason :initarg :reason :reader constraint-logic-budget-exceeded-reason)
   (budget :initarg :budget :reader constraint-logic-budget-exceeded-budget))
  (:documentation "Not an error. REASON is :STEPS (the step budget of an evaluation) or :STORE (the store could
not decide a question within its budget). Restart STORE-VALUE."))

(defun use-backend (backend &optional condition)
  "Invoke the restart USE-BACKEND with BACKEND, as CL:USE-VALUE does. NIL when there is none."
  (let ((restart (find-restart 'use-backend condition)))
    (when restart
      (invoke-restart restart backend))))

(defun read-allowance ()
  "Ask for a number on *QUERY-IO*: the arguments of an interactive STORE-VALUE."
  (format *query-io* "~&Allowance (a non-negative integer): ")
  (force-output *query-io*)
  (list (read *query-io*)))

(defun signal-budget-exceeded (reason budget)
  "For backends. Signal CONSTRAINT-LOGIC-BUDGET-EXCEEDED with REASON (:STEPS or :STORE) and BUDGET inside a
STORE-VALUE restart. The allowance a handler gave, or NIL when nobody handled it."
  (restart-case (signal 'constraint-logic-budget-exceeded :reason reason :budget budget)
    (store-value (allowance)
      :report "Go on with a further allowance."
      :interactive read-allowance
      allowance)))
