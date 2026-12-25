(in-package #:constraint-logic-protocol)

;;; Rules: (rule HEAD :- literal...), a literal an atom, (not atom), a built-in or (:where constraint...).

(defclass rule ()
  ((form :initarg :form :reader rule-form
         :documentation "The form the rule was read from.")
   (head :initarg :head :reader rule-head
         :documentation "The head atom.")
   (body :initarg :body :reader rule-body
         :documentation "The body literals without the :WHERE ones, in order, normalised: a negation is
(CL:NOT atom) and a built-in has its CL operator.")
   (given :initarg :given :reader rule-given-body
          :documentation "Internal: the literals of BODY as they were given, for the form of a condition.")
   (constraints :initarg :constraints :reader rule-constraints
                :documentation "The constraints of all :WHERE literals, in order.")
   (variables :initarg :variables :reader rule-variables
              :documentation "The variables of the rule, by first occurrence over the form.")
   (ordinary :initarg :ordinary :reader rule-ordinary :reader rule-logic-rule
             :documentation "The rule without its :WHERE literals as logic-protocol read it, for
LOGIC-PROTOCOL:STRATIFY."))
  (:documentation "A checked rule. PARSE-RULE makes them."))

(setf (documentation 'rule-form 'function)
      "The form RULE was read from, as it was given."
      (documentation 'rule-head 'function)
      "The head atom of RULE."
      (documentation 'rule-body 'function)
      "The body literals of RULE without the :WHERE ones, in order, normalised. logic-protocol reads NOT and the
built-in operators by the name of the symbol, in any package; here a negation is (CL:NOT atom) and a built-in
has the CL symbol (=, /=, <, <=, > or >=) as its operator, whatever was written, so a backend dispatches on
those symbols. A positive atom is as it was given."
      (documentation 'rule-constraints 'function)
      "The constraints of all :WHERE literals of RULE, in order, read exactly."
      (documentation 'rule-variables 'function)
      "The variables of RULE, by first occurrence over its form."
      (documentation 'rule-logic-rule 'function)
      "For backends. The logic-protocol rule object of the ordinary part of RULE: the rule without its :WHERE
literals, as LOGIC-PROTOCOL:PARSE-RULE read it, its literals as they were given. It is what
LOGIC-PROTOCOL:STRATIFY takes.")

(defmethod print-object ((rule rule) stream)
  (print-unreadable-object (rule stream :type t)
    (format stream "~S" (rule-form rule))))

(defun where-literal-p (literal)
  "True when LITERAL is (:where ...)."
  (and (consp literal) (eq (first literal) :where)))

(defun negated-literal-p (literal)
  "True when the body literal LITERAL is a negation, (not ATOM). NOT is read by the name of the symbol, in any
package, as logic-protocol reads it: (:not ATOM) is one too."
  (and (consp literal)
       (symbolp (first literal))
       (string= (symbol-name (first literal)) "NOT")))

(defun comparison-operator (literal)
  "The CL symbol, one of = /= < <= > >=, that the built-in LITERAL names by the name of its operator in any
package; NIL for another literal, the built-ins GLOB and PREFIX included."
  (and (lp:builtin-literal-p literal)
       (symbolp (first literal))
       (find (symbol-name (first literal)) '(= /= < <= > >=) :key #'symbol-name :test #'string=)))

(defun normal-literal (literal)
  "The body literal LITERAL as RULE-BODY has it: a negation as (CL:NOT atom), a comparison with its CL
operator, anything else as it is."
  (let ((operator (comparison-operator literal)))
    (cond ((negated-literal-p literal) (cons 'not (rest literal)))
          (operator (cons operator (rest literal)))
          (t literal))))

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
                (not (comparison-operator literal)))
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
(:STRICT-INEQUALITY, :STRING-BUILTINS, :AGGREGATES, :RULE-KIND). :WHERE is the name of the constraint literal
only: :WHERE literals with no :- before them, and an atom of the relation :WHERE, are :MALFORMED."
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
                          ;; a :where literal is a body literal: the :- comes before the first of them
                          (unless (or (null wheres)
                                      (member :- (ldiff literals (member-if #'where-literal-p literals))))
                            (malformed))
                          (unless (every #'proper-list-p wheres) (malformed))
                          (check-constraints (loop for literal in wheres append (rest literal)) form)))
           (head (lp:rule-head ordinary))
           (body (lp:rule-body ordinary)))
      (unless (eq (lp:rule-kind ordinary) :normal)
        (error 'constraint-logic-unsupported :feature :rule-kind :form form))
      ;; :where is no relation: not of the head, and not of a negated atom (a positive one is a :where literal)
      (when (or (eq (lp:atom-relation head) :where)
                (some (lambda (literal)
                        (and (negated-literal-p literal)
                             (eq (lp:atom-relation (second literal)) :where)))
                      body))
        (malformed))
      (check-body-literals body)
      (unless (safe-rule-p head body constraints)
        (error 'constraint-logic-syntax-error :reason :unsafe :form form))
      (make-instance 'rule :form form :head head :body (mapcar #'normal-literal body) :given body
                           :constraints constraints :variables (form-variables form) :ordinary ordinary))))
