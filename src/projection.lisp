(in-package #:constraint-logic-protocol)

;;; STORE-PROJECT of a LINEAR-STORE, and the exact elimination of integer variables. The projection of the
;;; integer points of a set is in general not the set of integer points of its projection (x = 2y: x is even),
;;; so an integer variable is eliminated by a step that is exact, or not at all.

(defun written-bounds (variable-specs)
  "The bounds of the variables of a projected problem as constraints: per variable (>= v L), then (<= v U)."
  (loop for spec in variable-specs
        for name = (op:variable-name spec)
        for lower = (op:variable-lower spec)
        for upper = (op:variable-upper spec)
        append (append (and lower (list (list '>= name lower)))
                       (and upper (list (list '<= name upper))))))

(defun project-rows (store rows variables budget)
  "ROWS over real variables projected onto VARIABLES: STORE-PROJECT without kinds."
  (multiple-value-bind (projected status)
      (apply #'op:project
             ;; VARIABLES are declared first, in the caller's order: it is the order of the result.
             (op:make-problem :variables (form-variables (list variables rows))
                              :constraints rows)
             variables (store-options store budget))
    (ecase status
      (:budget (values nil :budget))
      (:infeasible (values (list (list '<= 0 -1)) :infeasible))
      (:projected (values (append (written-bounds (op:problem-variables projected))
                                  (op:problem-constraints projected))
                          :projected)))))

(defun mentions-p (row variables)
  "True when the normal ROW mentions one of VARIABLES."
  (intersection (form-variables row) variables))

(defun project-out (rows variables project)
  "The normal ROWS with VARIABLES projected out of those that mention them, by PROJECT, a function of rows and the
variables to keep. Values as of STORE-PROJECT."
  (let ((mine (remove-if-not (lambda (row) (mentions-p row variables)) rows))
        (others (remove-if (lambda (row) (mentions-p row variables)) rows)))
    (if (null mine)
        (values rows :projected)
        (multiple-value-bind (projected status)
            (funcall project mine (set-difference (form-variables mine) variables))
          (if (eq status :projected)
              (values (append others projected) :projected)
              (values projected status))))))

(defun replace-variable (variable expression rows)
  "The normal ROWS with EXPRESSION for VARIABLE."
  (loop for row in rows
        collect (if (mentions-p row (list variable))
                    (normal-row (subst expression variable row))
                    row)))

(defun eliminate-integer (variable rows integers project)
  "The normal ROWS without the integer VARIABLE, when one of the exact steps applies: VARIABLE has one value by its
own rows; an equality over INTEGERS with the coefficient 1 or -1 on it defines it; every row that mentions it
is over INTEGERS with the coefficient 1 or -1 on it (the unit rule: the largest lower and the least upper side
are integers, so there is one between them exactly when they are in order). Values as of STORE-PROJECT; NIL, NIL
when none applies."
  (let ((mine (remove-if-not (lambda (row) (mentions-p row (list variable))) rows)))
    (flet ((unit-row-p (row)
             (and (subsetp (form-variables row) integers)
                  (unit-coefficient-p variable row))))
      (multiple-value-bind (lower upper) (own-bounds variable mine)
        (let ((definition (find-if (lambda (row) (and (eq (first row) '=) (unit-row-p row))) mine)))
          (cond ((and lower upper (> lower upper))
                 (values (list (list '<= 0 -1)) :infeasible))
                ((and lower (eql lower upper))
                 (values (replace-variable variable lower rows) :projected))
                (definition
                 (multiple-value-bind (terms constant) (integer-row definition)
                   ;; s v + rest = constant with s = 1 or -1: v = s constant - s rest
                   (let ((sign (cdr (assoc variable terms))))
                     (values (replace-variable variable
                                               (list* '+ (* sign constant)
                                                      (loop for (other . coefficient) in terms
                                                            unless (eq other variable)
                                                              collect (list '* (- (* sign coefficient)) other)))
                                               (remove definition rows))
                             :projected))))
                ((every #'unit-row-p mine)
                 (project-out (loop for row in rows
                                    collect (if (member row mine)
                                                (multiple-value-call #'written-row (first row) (integer-row row))
                                                row))
                              (list variable) project))
                (t (values nil nil))))))))

(defun eliminate-variables (system variables constraints project)
  "The rows of SYSTEM, which has kinds, without its variables that are not in VARIABLES: the real ones first, by
PROJECT, then the integers, each the first by first occurrence that an exact step takes out. Values as of
STORE-PROJECT. Signals CONSTRAINT-LOGIC-UNSUPPORTED, :INTEGER-ELIMINATION with CONSTRAINTS, when none does."
  (let* ((integers (system-integers system))
         (eliminated (set-difference (system-variables system) variables))
         (left (remove-if-not (lambda (variable) (and (member variable eliminated) (member variable integers)))
                              (system-variables system))))
    (multiple-value-bind (rows status)
        (project-out (mapcar #'normal-row (relaxed-rows system)) (set-difference eliminated integers) project)
      (flet ((impossible-row-p (row)
               ;; an equality over integers with a fraction for its constant
               (and (eq (first row) '=)
                    (subsetp (form-variables row) integers)
                    (not (integerp (nth-value 1 (integer-row row)))))))
        (loop
          (cond ((or (null left) (not (eq status :projected)))
                 (return (values rows status)))
                ((some #'impossible-row-p rows)
                 (return (values (list (list '<= 0 -1)) :infeasible))))
          (dolist (variable left (error 'constraint-logic-unsupported :feature :integer-elimination
                                                                      :form constraints))
            (multiple-value-bind (next next-status) (eliminate-integer variable rows integers project)
              (when next-status
                (setf rows next
                      status next-status
                      left (remove variable left))
                (return)))))))))

(defmethod store-project ((store linear-store) constraints variables &key budget)
  (let ((system (constraint-system constraints)))
    (flet ((project (rows variables) (project-rows store rows variables budget)))
      (cond ((system-refuted-p system)
             (values (list (list '<= 0 -1)) :infeasible))
            ((not (system-kinded-p system))
             (project (system-rows system) variables))
            (t
             (multiple-value-bind (rows status) (eliminate-variables system variables constraints #'project)
               (multiple-value-bind (projected status)
                   (if (eq status :projected) (project rows variables) (values rows status))
                 (if (eq status :projected)
                     ;; An equality of the result may make one more variable an integer. It is declared, so that
                     ;; the result read again declares the same variables.
                     (let ((integers (integers-by-equality (system-integers system) projected)))
                       (values (append (loop for variable in variables
                                             when (member variable integers)
                                               collect (list :integer variable))
                                       projected)
                               :projected))
                     (values projected status)))))))))
