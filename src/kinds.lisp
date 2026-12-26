(in-package #:constraint-logic-protocol)

;;; Integer and Boolean variables: the arithmetic of rows over integers, and a list of constraints read for its
;;; kinds. A kind is a constraint, (:integer x) or (:boolean x); (:boolean x) is (:integer x) (>= x 0) (<= x 1).
;;; Nothing here asks a store.

(defun row-terms (row)
  "ROW, (relation e e), with its variables on the left and its constant on the right: the terms
((variable . coefficient) ...) without zeros, and the constant."
  (multiple-value-bind (terms constant) (op:linear-form (list '- (second row) (third row)))
    (values terms (- constant))))

(defun written-row (relation terms constant)
  "The row whose ROW-TERMS are TERMS and CONSTANT."
  (list relation
        (if terms
            (cons '+ (loop for (variable . coefficient) in terms collect (list '* coefficient variable)))
            0)
        constant))

(defun normal-row (row)
  "ROW with each of its variables once, and only those that count."
  (multiple-value-call #'written-row (first row) (row-terms row)))

(defun integer-row (row)
  "The ROW-TERMS of ROW scaled to coprime integer coefficients and, for an inequality, with the constant rounded
to the integer the row then means when all its variables are integers. The constant of an equality is not
rounded: over integers a fraction there says that the row cannot hold."
  (multiple-value-bind (terms constant) (row-terms row)
    (if (null terms)
        (values '() constant)
        ;; GCD from 0, so that the divisor is positive also for a single negative coefficient: a negative one
        ;; would turn the relation around
        (let* ((multiple (reduce #'lcm terms :key (lambda (term) (denominator (cdr term))) :initial-value 1))
               (divisor (reduce #'gcd terms :key (lambda (term) (* multiple (cdr term))) :initial-value 0))
               (scale (/ multiple divisor))
               (constant (* scale constant)))
          (values (loop for (variable . coefficient) in terms collect (cons variable (* scale coefficient)))
                  (ecase (first row)
                    (<= (floor constant))
                    (>= (ceiling constant))
                    (= constant)))))))

(defun unit-coefficient-p (variable row)
  "True when VARIABLE has the coefficient 1 or -1 in ROW scaled to coprime integer coefficients."
  (member (cdr (assoc variable (integer-row row))) '(1 -1)))

(defun own-bounds (variable rows)
  "The least and the greatest integer that those of ROWS that mention VARIABLE alone allow it, NIL for a side they
leave open. The first is larger than the second when they allow none."
  (let ((lower nil)
        (upper nil))
    (dolist (row rows (values lower upper))
      (multiple-value-bind (terms constant) (integer-row row)
        (when (and terms (null (rest terms)) (eq (car (first terms)) variable))
          ;; the one coefficient is 1 or -1
          (let* ((sign (cdr (first terms)))
                 (value (* sign constant))
                 (relation (first row)))
            (when (or (eq relation '=) (eq relation (if (plusp sign) '>= '<=)))
              (setf lower (max (ceiling value) (or lower (ceiling value)))))
            (when (or (eq relation '=) (eq relation (if (plusp sign) '<= '>=)))
              (setf upper (min (floor value) (or upper (floor value)))))))))))

(defun integers-by-equality (integers rows)
  "INTEGERS and the variables that the equalities among ROWS make integers: in an equality with coprime integer
coefficients and an integer constant, the one variable that is not an integer yet, with the coefficient 1 or
-1; repeated until nothing changes."
  (let ((equalities (remove '= rows :key #'first :test-not #'eq)))
    (loop
      (let ((new (dolist (row equalities)
                   (multiple-value-bind (terms constant) (integer-row row)
                     (let ((others (remove-if (lambda (term) (member (car term) integers)) terms)))
                       (when (and (integerp constant)
                                  others
                                  (null (rest others))
                                  (member (cdr (first others)) '(1 -1)))
                         (return (car (first others)))))))))
        (if new
            (push new integers)
            (return integers))))))

(defstruct (constraint-system (:conc-name system-)
                              (:constructor make-constraint-system
                                            (rows positions variables integers booleans kinded-p refuted-p))
                              (:copier copy-system)
                              (:predicate nil))
  "A list of constraints read for its kinds: its ROWS, the constraints that are no declaration, with their
POSITIONS in the list; the VARIABLES by first occurrence; the INTEGERS among them, declared or made so by an
equality; the BOOLEANS, declared; KINDED-P, whether a variable is declared at all (when none is, the integers
are constants and the system is one of real variables); REFUTED-P, whether a declaration over a constant does
not hold."
  (rows '() :type list)
  (positions '() :type list)
  (variables '() :type list)
  (integers '() :type list)
  (booleans '() :type list)
  kinded-p
  refuted-p)

(defun constraint-system (constraints &rest others)
  "CONSTRAINTS read for their kinds. The variables only OTHERS mention come last and are free."
  (let* ((declarations (remove-if-not #'kind-declaration-p constraints))
         (rows (remove-if #'kind-declaration-p constraints))
         (declared (form-variables declarations)))
    (make-constraint-system
     rows
     (loop for constraint in constraints
           for position from 0
           unless (kind-declaration-p constraint)
             collect position)
     (form-variables (cons constraints others))
     (integers-by-equality declared rows)
     (form-variables (remove :boolean declarations :key #'first :test-not #'eq))
     (and declared t)
     (and (some #'refuted-constraint-p declarations) t))))

(defun relaxed-rows (system)
  "The rows of SYSTEM and those that keep its Booleans within 0 and 1."
  (append (system-rows system)
          (loop for variable in (system-booleans system)
                collect (list '>= variable 0)
                collect (list '<= variable 1))))

(defun zero-one-system-p (system)
  "True when every variable of SYSTEM is an integer that :BOOLEAN or its own rows keep within 0 and 1. A bound that
only follows from rows of several variables does not count."
  (every (lambda (variable)
           (and (member variable (system-integers system))
                (or (member variable (system-booleans system))
                    (multiple-value-bind (lower upper) (own-bounds variable (system-rows system))
                      (and lower upper (<= 0 lower) (<= upper 1))))))
         (system-variables system)))

(defun system-problem (system &key objective soft levels zero-one-p)
  "The optimize-protocol problem of SYSTEM: the id of a row is its position among the rows of SYSTEM; the SOFT
constraints, of LEVELS, come after them. With no kind it is the problem of real variables. With ZERO-ONE-P every
variable is a Boolean."
  (flet ((variable-spec (variable)
           (cond ((or zero-one-p (member variable (system-booleans system)))
                  (list variable :kind :boolean))
                 ((and (system-kinded-p system) (member variable (system-integers system)))
                  (list variable :kind :integer))
                 (t variable))))
    (op:make-problem :variables (mapcar #'variable-spec (system-variables system))
                     :constraints (append (system-rows system) soft)
                     :objective objective
                     :levels levels)))
