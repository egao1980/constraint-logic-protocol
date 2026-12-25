(in-package #:constraint-logic-protocol)

;;; Rules: (rule HEAD :- literal...), a literal an atom, (not atom), a built-in or (:where constraint...).

(defclass rule ()
  ((form :initarg :form :reader rule-form
         :documentation "The form the rule was read from.")
   (head :initarg :head :reader rule-head
         :documentation "The head atom.")
   (body :initarg :body :reader rule-body
         :documentation "The body literals without the :WHERE ones, in order.")
   (constraints :initarg :constraints :reader rule-constraints
                :documentation "The constraints of all :WHERE literals, in order.")
   (variables :initarg :variables :reader rule-variables
              :documentation "The variables of the rule, by first occurrence over the form."))
  (:documentation "A checked rule. PARSE-RULE makes them."))

(define-stub parse-rule (form)
  "Read FORM, (rule HEAD :- literal...), into a RULE; a RULE is returned as it is. Signals
CONSTRAINT-LOGIC-SYNTAX-ERROR (:MALFORMED, :NON-LINEAR, :UNSAFE) and CONSTRAINT-LOGIC-UNSUPPORTED
(:STRICT-INEQUALITY, :STRING-BUILTINS, :AGGREGATES, :RULE-KIND).")
