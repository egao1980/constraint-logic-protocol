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
              :documentation "The variables of the rule, by first occurrence over the form.")
   (ordinary :initarg :ordinary :reader rule-ordinary
             :documentation "Internal: the rule without its :WHERE literals as logic-protocol read it, for
LOGIC-PROTOCOL:STRATIFY."))
  (:documentation "A checked rule. PARSE-RULE makes them."))

(defmethod print-object ((rule rule) stream)
  (print-unreadable-object (rule stream :type t)
    (format stream "~S" (rule-form rule))))

(defun where-literal-p (literal)
  "True when LITERAL is (:where ...)."
  (and (consp literal) (eq (first literal) :where)))

(defun negated-literal-p (literal)
  "True when the body literal LITERAL is (not atom)."
  (and (consp literal) (eq (first literal) 'not)))

(defun positive-atom-p (literal)
  "True when the body literal LITERAL is an atom: not negated, not a built-in, not an aggregate."
  (not (or (negated-literal-p literal)
           (lp:builtin-literal-p literal)
           (lp:aggregate-literal-p literal))))

(defun rule-positive-atoms (rule)
  "The positive body atoms of RULE, in order."
  (remove-if-not #'positive-atom-p (rule-body rule)))

(defun check-body-literals (body)
  "Refuse what 0.1.0 does not evaluate among the literals BODY: aggregates, and the built-ins other than the six
comparisons (GLOB and PREFIX: logic-protocol exports no evaluator for them)."
  (dolist (literal body)
    (cond ((lp:aggregate-literal-p literal)
           (error 'constraint-logic-unsupported :feature :aggregates :form literal))
          ((and (lp:builtin-literal-p literal)
                (not (member (first literal) '(= /= < <= > >=))))
           (error 'constraint-logic-unsupported :feature :string-builtins :form literal)))))

(defun safe-rule-p (head body constraints)
  "Every variable of HEAD is in a positive atom of BODY or in CONSTRAINTS, and every variable of a negated atom
or of a built-in is in a positive atom."
  (let* ((bound (form-variables (remove-if-not #'positive-atom-p body)))
         (numeric (form-variables constraints)))
    (and (every (lambda (variable) (or (member variable bound) (member variable numeric)))
                (form-variables head))
         (every (lambda (literal)
                  (or (positive-atom-p literal)
                      (subsetp (form-variables (rest literal)) bound)))
                body))))

(defun parse-rule (form)
  "Read FORM, (rule HEAD :- literal...), into a RULE; a RULE is returned as it is. Signals
CONSTRAINT-LOGIC-SYNTAX-ERROR (:MALFORMED, :NON-LINEAR, :UNSAFE) and CONSTRAINT-LOGIC-UNSUPPORTED
(:STRICT-INEQUALITY, :STRING-BUILTINS, :AGGREGATES, :RULE-KIND)."
  (when (typep form 'rule)
    (return-from parse-rule form))
  (flet ((malformed ()
           (error 'constraint-logic-syntax-error :reason :malformed :form form)))
    (let* ((literals (and (consp form) (proper-list-p form) (cddr form)))
           (wheres (remove-if-not #'where-literal-p literals))
           ;; the ordinary part is logic-protocol's to read: what it refuses is refused here, with the form given
           (ordinary (handler-case
                         (lp:parse-rule (if wheres
                                            (list* (first form) (second form)
                                                   (remove-if #'where-literal-p literals))
                                            form))
                       (lp:logic-syntax-error () (malformed))))
           (constraints (progn
                          (unless (every #'proper-list-p wheres) (malformed))
                          (check-constraints (loop for literal in wheres append (rest literal)) form)))
           (head (lp:rule-head ordinary))
           (body (lp:rule-body ordinary)))
      (unless (eq (lp:rule-kind ordinary) :normal)
        (error 'constraint-logic-unsupported :feature :rule-kind :form form))
      (check-body-literals body)
      (unless (safe-rule-p head body constraints)
        (error 'constraint-logic-syntax-error :reason :unsafe :form form))
      (make-instance 'rule :form form :head head :body body :constraints constraints
                           :variables (form-variables form) :ordinary ordinary))))
