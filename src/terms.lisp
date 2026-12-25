(in-package #:constraint-logic-protocol)

;;; Forms: variables, renaming, the order on forms, and the checks every constraint list goes through.

(defun proper-list-p (form)
  "True when FORM is a list that ends in NIL."
  (and (listp form) (null (cdr (last form)))))

(defun form-variables (form)
  "The logic variables of FORM, any tree, by first occurrence."
  (let ((variables '()))
    (labels ((walk (x)
               (cond ((consp x) (walk (car x)) (walk (cdr x)))
                     ((lp:logic-variable-p x) (pushnew x variables)))))
      (walk form))
    (nreverse variables)))

(defun flat-atom-p (form)
  "True when FORM, read exactly, is an atom of logic-protocol whose arguments are constants and variables."
  (let ((form (lp:exact-form form)))
    (and (lp:logic-atom-p form)
         (notany #'consp (lp:atom-args form)))))

(defun canonical-name (index)
  "The INDEX-th name of the renaming by first occurrence: ?0, ?1, ..."
  (intern (format nil "?~D" index) '#:constraint-logic-protocol))

(defun canonical-names (variables)
  "An association list that renames VARIABLES, in order, ?0 ?1 ..."
  (loop for variable in variables
        for index from 0
        collect (cons variable (canonical-name index))))

(defun rename-apart (form avoid)
  "FORM with fresh names for its variables, none of them in AVOID nor in FORM. Second value: the renaming."
  (let* ((variables (form-variables form))
         (taken (append avoid variables))
         (renaming (loop with index = 0
                         for variable in variables
                         collect (cons variable
                                       (loop for name = (canonical-name index)
                                             do (incf index)
                                             unless (member name taken) return name)))))
    (values (sublis renaming form) renaming)))

(defun form< (a b)
  "The order on forms: an atom before a list, atoms by LOGIC-PROTOCOL:TERM< (a rational before a symbol,
rationals by value, symbols by name), lists element by element with a proper prefix first."
  (cond ((and (consp a) (consp b))
         (loop for (x . more-a) on a
               for (y . more-b) on b
               do (cond ((form< x y) (return t))
                        ((form< y x) (return nil))
                        ((null more-a) (return (and more-b t)))
                        ((null more-b) (return nil)))))
        ((consp a) nil)
        ((consp b) t)
        ((null a) (and b t))
        ((null b) nil)
        (t (lp:term< a b))))

(defun non-number-leaf-p (expression)
  "True when the expression has an operand that is neither a rational nor a variable: a number is needed there."
  (cond ((consp expression) (some #'non-number-leaf-p (rest expression)))
        ((rationalp expression) nil)
        (t (not (lp:logic-variable-p expression)))))

(defun constraint-over-non-number-p (constraint)
  "True when CONSTRAINT, (relation e e), has a non-number where a number is needed. Such a constraint does not hold."
  (some #'non-number-leaf-p (rest constraint)))

(defun placeholder-expression (expression)
  "EXPRESSION with every operand that is not a number replaced by a variable, so that its linearity alone is read."
  (cond ((consp expression) (cons (first expression) (mapcar #'placeholder-expression (rest expression))))
        ((or (rationalp expression) (lp:logic-variable-p expression)) expression)
        (t '?constant)))

(defun check-constraints (constraints carrier)
  "Check CONSTRAINTS, the elements of a :WHERE, in order; returns them read exactly. CARRIER is the form a
:MALFORMED error carries. Signals CONSTRAINT-LOGIC-SYNTAX-ERROR (:MALFORMED, :NON-LINEAR) and
CONSTRAINT-LOGIC-UNSUPPORTED (:STRICT-INEQUALITY)."
  (unless (and (proper-list-p constraints)
               (every (lambda (constraint)
                        (and (consp constraint)
                             (proper-list-p constraint)
                             (= (length constraint) 3)
                             (member (first constraint) '(<= >= = < > /=))))
                      constraints))
    (error 'constraint-logic-syntax-error :reason :malformed :form carrier))
  (loop for given in constraints
        for constraint = (lp:exact-form given)
        do (when (member (first constraint) '(< > /=))
             (error 'constraint-logic-unsupported :feature :strict-inequality :form given))
           ;; a symbol or a string where a number is needed is not a defect of the form: the constraint does
           ;; not hold. Only the shape of the expressions is read here.
           (handler-case (dolist (side (rest constraint))
                           (op:linear-form (placeholder-expression side)))
             (op:optimize-syntax-error ()
               (error 'constraint-logic-syntax-error :reason :non-linear :form given)))
        collect constraint))
