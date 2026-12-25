(in-package #:constraint-logic-protocol)

;;; Forms: variables, renaming, the order on forms, and the checks every constraint list goes through.

(defun proper-list-p (form)
  "True when FORM is a list that ends in NIL: neither dotted nor circular."
  (do ((fast form (cddr fast))
       (slow form (cdr slow))
       (startp t nil))
      (nil)
    (cond ((null fast) (return t))
          ((atom fast) (return nil))
          ((and (eq fast slow) (not startp)) (return nil))
          ((null (cdr fast)) (return t))
          ((atom (cdr fast)) (return nil)))))

(defun form-variables (form)
  "The logic variables of FORM, any tree, by first occurrence."
  (let ((variables '()))
    (labels ((walk (x)
               (cond ((consp x) (walk (car x)) (walk (cdr x)))
                     ((lp:logic-variable-p x) (pushnew x variables)))))
      (walk form))
    (nreverse variables)))

(defun flat-atom-p (form)
  "True when FORM, read exactly, is an atom of logic-protocol whose arguments are constants and variables, of a
relation other than :WHERE: that name is the constraint literal's."
  (let ((form (lp:exact-form form)))
    (and (lp:logic-atom-p form)
         (not (eq (lp:atom-relation form) :where))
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

(defun kind-declaration-p (constraint)
  "True when CONSTRAINT is (:integer x) or (:boolean x)."
  (and (member (first constraint) '(:integer :boolean)) t))

(defun constant-kind-p (constraint)
  "True when CONSTRAINT is a kind declaration over a constant: it is decided on reading."
  (and (kind-declaration-p constraint)
       (not (lp:logic-variable-p (second constraint)))))

(defun refuted-constraint-p (constraint)
  "True when CONSTRAINT is seen not to hold without asking a store: a kind declaration over a constant that is
not of the kind (an integer; 0 or 1 for a Boolean), or a relation with a non-number where a number is needed."
  (cond ((constant-kind-p constraint)
         (let ((constant (lp:exact-form (second constraint))))
           (not (if (eq (first constraint) :boolean)
                    (member constant '(0 1))
                    (integerp constant)))))
        ((kind-declaration-p constraint) nil)
        (t (some #'non-number-leaf-p (rest constraint)))))

(defun settle-constraints (constraints)
  "Decide what no store is needed for. Values: CONSTRAINTS without the kind declarations over constants, and
whether one of CONSTRAINTS does not hold whatever its variables are."
  (values (remove-if #'constant-kind-p constraints)
          (and (some #'refuted-constraint-p constraints) t)))

(defun proper-expression-p (expression)
  "True when EXPRESSION, any tree, has no list that ends in something else than NIL."
  (or (atom expression)
      (and (proper-list-p expression)
           (every #'proper-expression-p expression))))

(defun placeholder-expression (expression)
  "EXPRESSION with every operand that is neither a number nor a variable replaced by a variable, so that its
linearity alone is read. A number stays, also one that is not a finite real: optimize-protocol refuses it."
  (cond ((consp expression) (cons (first expression) (mapcar #'placeholder-expression (rest expression))))
        ((or (numberp expression) (lp:logic-variable-p expression)) expression)
        (t '?constant)))

(defun check-constraints (constraints carrier)
  "Check CONSTRAINTS, the elements of a :WHERE, in order; returns them read exactly. CARRIER is the form a
:MALFORMED error carries. Signals CONSTRAINT-LOGIC-SYNTAX-ERROR (:MALFORMED: not a list of relations of two
expressions and of kind declarations of one variable or constant, or an expression with a dotted list;
:NON-LINEAR: an expression that is not linear, or a number that is not a finite real) and
CONSTRAINT-LOGIC-UNSUPPORTED (:STRICT-INEQUALITY)."
  (unless (and (proper-list-p constraints)
               (every (lambda (constraint)
                        (and (consp constraint)
                             (proper-list-p constraint)
                             (if (kind-declaration-p constraint)
                                 (and (= (length constraint) 2)
                                      (atom (second constraint)))
                                 (and (= (length constraint) 3)
                                      (member (first constraint) '(<= >= = < > /=))
                                      (every #'proper-expression-p (rest constraint))))))
                      constraints))
    (error 'constraint-logic-syntax-error :reason :malformed :form carrier))
  (loop for given in constraints
        for constraint = (lp:exact-form given)
        do (when (member (first constraint) '(< > /=))
             (error 'constraint-logic-unsupported :feature :strict-inequality :form given))
           ;; a symbol or a string where a number is needed is not a defect of the form: the constraint does
           ;; not hold. Only the shape of the expressions and their numbers are read here.
           (handler-case (dolist (side (rest constraint))
                           (op:linear-form (placeholder-expression side)))
             (op:optimize-syntax-error ()
               (error 'constraint-logic-syntax-error :reason :non-linear :form given)))
        collect constraint))

(defun check-expression (expression variables)
  "EXPRESSION read exactly, when it is a linear expression over VARIABLES and numbers. Signals
CONSTRAINT-LOGIC-SYNTAX-ERROR with EXPRESSION as given: :MALFORMED when it has a dotted list, else :NON-LINEAR
(not linear, a number that is not a finite real, a constant that is not a number, a variable that is not one of
VARIABLES)."
  (unless (proper-expression-p expression)
    (error 'constraint-logic-syntax-error :reason :malformed :form expression))
  (let ((exact (lp:exact-form expression)))
    (labels ((operands-known-p (e)
               (cond ((consp e) (every #'operands-known-p (rest e)))
                     ((rationalp e) t)
                     (t (and (member e variables) t)))))
      (unless (and (operands-known-p exact)
                   (handler-case (progn (op:linear-form exact) t)
                     (op:optimize-syntax-error () nil)))
        (error 'constraint-logic-syntax-error :reason :non-linear :form expression)))
    exact))
