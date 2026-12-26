(in-package #:constraint-logic-protocol)

;;; Conditions, and the two functions that go with their restarts.

(defun tree-form-p (form)
  "True when FORM is conses over symbols, numbers, characters and strings with no cycle; parts may be shared. Any
other object is not looked into, so it makes the answer NIL."
  (let ((states (make-hash-table :test 'eq)))
    (labels ((visit (form)
               (let ((spine '()))
                 (loop while (consp form)
                       do (case (gethash form states)
                            (:open (return-from tree-form-p nil))
                            (:done (return)))
                          (setf (gethash form states) :open)
                          (push form spine)
                          (visit (car form))
                          (setf form (cdr form)))
                 (unless (typep form '(or cons symbol number character string))
                   (return-from tree-form-p nil))
                 (dolist (cons spine) (setf (gethash cons states) :done)))))
      (visit form)
      t)))

(defun report-form (stream form control &rest arguments)
  "FORMAT of CONTROL and ARGUMENTS to STREAM, with labels (#1=) when FORM, one of the ARGUMENTS, may be circular: its
report would not end without them. A form that only shares structure, as a literal rule of a compiled file does,
prints as it reads."
  (let ((*print-circle* (or *print-circle* (not (tree-form-p form)))))
    (apply #'format stream control arguments)))

(define-condition constraint-logic-error (error) ()
  (:documentation "The root of this protocol's errors."))

(define-condition constraint-logic-syntax-error (constraint-logic-error)
  ((form :initarg :form :reader constraint-logic-syntax-error-form)
   (reason :initarg :reason :reader constraint-logic-syntax-error-reason))
  (:documentation "A form that cannot be read. REASON is one of :MALFORMED, :NON-LINEAR, :UNSAFE, :NOT-GROUND,
:INFEASIBLE-FACT.")
  (:report (lambda (condition stream)
             (let ((form (constraint-logic-syntax-error-form condition)))
               (report-form stream form "constraint-logic-protocol: syntax error (~(~S~)) in ~S"
                            (constraint-logic-syntax-error-reason condition) form)))))

(define-condition constraint-logic-unsupported (constraint-logic-error)
  ((feature :initarg :feature :reader constraint-logic-unsupported-feature)
   (form :initarg :form :reader constraint-logic-unsupported-form))
  (:documentation "Something this protocol refuses. FEATURE is one of :STRICT-INEQUALITY, :STRING-BUILTINS,
:AGGREGATES, :RULE-KIND, :CONSTRAINT-NEGATION, :CONSTRAINT-BUILTIN, :INTEGER-ELIMINATION (an integer variable
that no exact step eliminates; FORM is the list of constraints), :STRENGTHS (a store that has no soft constraints;
FORM is the list of them) and :VARIABLE-NAME (a variable, FORM, that cannot be named in the problem of an
optimum).")
  (:report (lambda (condition stream)
             (let ((form (constraint-logic-unsupported-form condition)))
               (report-form stream form "constraint-logic-protocol: not supported (~(~S~)): ~S"
                            (constraint-logic-unsupported-feature condition) form)))))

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
  (:documentation "Not an error. REASON is :STEPS (the step budget of an evaluation), :STORE (the store could
not decide a question within its budget) or :SIZE (a derived fact has a number larger than the size limit of
the evaluation, see *CONSTRAINT-LOGIC-SIZE-LIMIT*). Restart STORE-VALUE."))

(define-condition constraint-logic-undecided (constraint-logic-error)
  ((form :initarg :form :reader constraint-logic-undecided-form)
   (budget :initarg :budget :reader constraint-logic-undecided-budget))
  (:documentation "The store could not decide within its budget whether a base fact of a write can hold, and
nobody gave a new budget through STORE-VALUE on the CONSTRAINT-LOGIC-BUDGET-EXCEEDED (:STORE) signalled first.
FORM is the fact form as given, BUDGET the budget of the store. The program is as it was.")
  (:report (lambda (condition stream)
             (let ((form (constraint-logic-undecided-form condition)))
               (report-form stream form
                            "constraint-logic-protocol: the store could not decide within its budget ~S whether ~
                             the base fact ~S can hold"
                            (constraint-logic-undecided-budget condition) form)))))

(setf (documentation 'constraint-logic-syntax-error-form 'function)
      "The form a CONSTRAINT-LOGIC-SYNTAX-ERROR is about: for :MALFORMED the form that was given, for :UNSAFE the
rule form, for :NON-LINEAR the constraint (or the expression given to FACT-BOUNDS), for :NOT-GROUND the atom,
for :INFEASIBLE-FACT the fact form."
      (documentation 'constraint-logic-syntax-error-reason 'function)
      "The reason of a CONSTRAINT-LOGIC-SYNTAX-ERROR: :MALFORMED, :NON-LINEAR, :UNSAFE, :NOT-GROUND or
:INFEASIBLE-FACT."
      (documentation 'constraint-logic-unsupported-feature 'function)
      "What a CONSTRAINT-LOGIC-UNSUPPORTED refuses: :STRICT-INEQUALITY, :STRING-BUILTINS, :AGGREGATES, :RULE-KIND,
:CONSTRAINT-NEGATION, :CONSTRAINT-BUILTIN or :INTEGER-ELIMINATION."
      (documentation 'constraint-logic-unsupported-form 'function)
      "The form a CONSTRAINT-LOGIC-UNSUPPORTED is about: the constraint for :STRICT-INEQUALITY, the rule form for
:RULE-KIND, the list of constraints for :INTEGER-ELIMINATION, the literal, as it was given, for the other
features."
      (documentation 'constraint-logic-unbounded-recursion-relations 'function)
      "The budgeted relations of a CONSTRAINT-LOGIC-UNBOUNDED-RECURSION: those of the recursive components that
have an open position."
      (documentation 'constraint-logic-budget-exceeded-reason 'function)
      "The reason of a CONSTRAINT-LOGIC-BUDGET-EXCEEDED: :STEPS, :STORE or :SIZE."
      (documentation 'constraint-logic-budget-exceeded-budget 'function)
      "The budget a CONSTRAINT-LOGIC-BUDGET-EXCEEDED ran out of: the step budget of the write for :STEPS, the
budget of the store for :STORE, the size limit in force (bits, see *CONSTRAINT-LOGIC-SIZE-LIMIT*) for :SIZE."
      (documentation 'constraint-logic-undecided-form 'function)
      "The fact form, as given, of a CONSTRAINT-LOGIC-UNDECIDED."
      (documentation 'constraint-logic-undecided-budget 'function)
      "The budget of the store that could not decide the fact of a CONSTRAINT-LOGIC-UNDECIDED.")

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
  "For backends. Signal CONSTRAINT-LOGIC-BUDGET-EXCEEDED with REASON and BUDGET inside a STORE-VALUE restart.
The allowance a handler gave, or NIL when nobody handled it. REASON :STEPS, BUDGET the step budget: the
allowance is the number of further steps. REASON :STORE, BUDGET the budget of the store: the allowance is the
budget to ask the question again with (see CALL-DECIDING). REASON :SIZE, BUDGET the size limit in force, in
bits: the allowance is the new limit for the rest of the evaluation."
  (restart-case (signal 'constraint-logic-budget-exceeded :reason reason :budget budget)
    (store-value (allowance)
      :report "Go on with a further allowance."
      :interactive read-allowance
      allowance)))
