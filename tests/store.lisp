(in-package #:constraint-logic-protocol/tests)

;;; The store: MAKE-STORE, the defaults, the seven generic functions on a LINEAR-STORE, budgets, and the
;;; conditions of optimize-protocol passing through.

(deftest make-store-makes-a-linear-store
  (let* ((backend (simplex))
         (store (make-store :backend backend :budget 77)))
    (ok (typep store 'linear-store))
    (ok (typep store 'store))
    (ok (eq (store-backend store) backend))
    (ok (eql (store-budget store) 77))))

(deftest make-store-defaults
  (ok (null (store-backend (make-store))))
  (ok (integerp *store-budget*))
  (ok (not (minusp *store-budget*)))
  (let ((*store-budget* 55))
    (ok (eql (store-budget (make-store)) 55))))

(deftest default-store-is-the-special-or-a-fresh-store
  (let* ((mine (exact-store))
         (*constraint-store* mine))
    (ok (eq (default-store) mine)))
  (let ((*constraint-store* nil))
    (let ((a (default-store)) (b (default-store)))
      (ok (typep a 'linear-store))
      (ok (not (eq a b)))
      (ok (null (store-backend a))))))

(deftest the-store-functions-are-generic
  (dolist (name '(store-satisfiable-p store-entails-p store-project store-subsumes-p
                  store-bounds store-sample store-core store-backend store-budget))
    (ok (typep (fdefinition name) 'generic-function) (format nil "~(~A~) is generic" name))))

;;; Satisfiability

(deftest store-satisfiable-p-answers
  (let ((store (exact-store)))
    (ok (equal (multiple-value-list (store-satisfiable-p store '((>= ?x 1) (<= ?x 2)))) '(t t)))
    (ok (equal (multiple-value-list (store-satisfiable-p store '((>= ?x 3) (<= ?x 2)))) '(nil t)))
    (ok (equal (multiple-value-list (store-satisfiable-p store '())) '(t t)))
    (ok (equal (multiple-value-list (store-satisfiable-p store '((<= 1 2)))) '(t t)))
    (ok (equal (multiple-value-list (store-satisfiable-p store '((<= 2 1)))) '(nil t)))
    (ok (equal (multiple-value-list
                (store-satisfiable-p store '((<= (+ ?x ?y) 4) (>= ?x 3) (>= ?y 1))))
               '(t t)))
    (ok (equal (multiple-value-list
                (store-satisfiable-p store '((<= (+ ?x ?y) 4) (>= ?x 3) (>= ?y 3/2))))
               '(nil t)))))

;;; Entailment

(deftest store-entails-p-answers
  (let ((store (exact-store)))
    (multiple-value-bind (entailed evidence decided) (store-entails-p store '((>= ?x 1)) '(>= ?x 0))
      (ok (eq entailed t))
      (ok (eq decided t))
      ;; an id in the evidence is the 0-based position of a constraint in the list
      (ok (eq t (op:check-entailment (op:make-problem :variables '(?x) :constraints '((>= ?x 1)))
                                     '(>= ?x 0) evidence))))
    (multiple-value-bind (entailed evidence decided) (store-entails-p store '((>= ?x 1)) '(>= ?x 2))
      (ok (null entailed))
      (ok (eq decided t))
      (ok (eq (first evidence) :not-entailed)))
    ;; constraints that cannot hold entail everything
    (ok (eq t (store-entails-p store '((>= ?x 1) (<= ?x 0)) '(>= ?x 100))))
    ;; an equality
    (ok (eq t (store-entails-p store '((<= ?x ?y) (<= ?y ?x)) '(= ?x ?y))))
    (ok (null (store-entails-p store '((<= ?x ?y)) '(= ?x ?y))))
    ;; ground
    (ok (eq t (store-entails-p store '() '(>= 250 200))))
    (ok (null (store-entails-p store '() '(>= 150 200))))))

(deftest store-entails-p-evidence-names-positions
  ;; ?y <= 20 - ?x <= 16, from the constraints at the positions 1 and 2
  (let ((store (exact-store))
        (constraints '((>= ?y 7) (>= ?x 4) (<= (+ ?x ?y) 20))))
    (multiple-value-bind (entailed evidence decided) (store-entails-p store constraints '(<= ?y 30))
      (ok (and entailed decided))
      (ok (eq (first evidence) :entailed))
      (ok (eq t (op:check-entailment (op:make-problem :variables '(?y ?x) :constraints constraints)
                                     '(<= ?y 30) evidence)))
      ;; the evidence is about these constraints at these positions, not about others
      (ng (op:check-entailment (op:make-problem :variables '(?y ?x)
                                                :constraints '((>= ?y 7) (<= (+ ?x ?y) 20) (>= ?x 4)))
                               '(<= ?y 30) evidence)))))

(deftest store-entails-p-about-a-variable-the-constraints-do-not-mention
  (let ((store (exact-store)))
    (multiple-value-bind (entailed evidence decided) (store-entails-p store '((>= ?x 1)) '(>= ?y 0))
      (declare (ignore evidence))
      (ok (null entailed))
      (ok (eq decided t)))
    (ok (eq t (store-entails-p store '((>= ?x 1)) '(>= (+ ?x (- ?y ?y)) 1))))))

;;; Projection

(deftest store-project-writes-the-canonical-list
  (let ((store (exact-store))
        (constraints '((<= 200 ?wa) (<= ?wa 320) (>= ?wb 100) (<= (+ ?wa ?wb 8) ?t))))
    (ok (equal (multiple-value-list (store-project store constraints '(?wa ?t)))
               '(((>= ?wa 200) (<= ?wa 320) (<= (+ (* 1 ?wa) (* -1 ?t)) -108)) :projected)))
    ;; the caller's order is the order of the result
    (ok (equal (multiple-value-list (store-project store constraints '(?t ?wa)))
               '(((>= ?wa 200) (<= ?wa 320) (<= (+ (* -1 ?t) (* 1 ?wa)) -108)) :projected)))
    (ok (equal (multiple-value-list (store-project store constraints '(?t)))
               '(((>= ?t 308)) :projected)))
    (ok (equal (multiple-value-list (store-project store constraints '()))
               '(nil :projected)))))

(deftest store-project-keeps-fixed-and-equal-variables
  ;; the store rewrites no pattern: a fixed variable has two equal bounds, an equality stays a constraint
  (let ((store (exact-store)))
    (ok (equal (multiple-value-list (store-project store '((= ?y (+ ?x 1)) (= ?x 3)) '(?y)))
               '(((>= ?y 4) (<= ?y 4)) :projected)))
    (ok (equal (multiple-value-list (store-project store '((= ?x ?y) (>= ?y 0)) '(?x ?y)))
               '(((>= ?y 0) (= (+ (* 1 ?x) (* -1 ?y)) 0)) :projected)))))

(deftest store-project-onto-a-variable-the-constraints-do-not-mention
  (let ((store (exact-store)))
    (ok (equal (multiple-value-list (store-project store '((>= ?x 0)) '(?x ?z)))
               '(((>= ?x 0)) :projected)))
    (ok (equal (multiple-value-list (store-project store '() '(?z)))
               '(nil :projected)))))

(deftest store-project-of-constraints-that-cannot-hold
  (let ((store (exact-store)))
    (ok (equal (multiple-value-list (store-project store '((>= ?x 3) (<= ?x 2)) '(?x)))
               '(((<= 0 -1)) :infeasible)))
    (ok (equal (multiple-value-list (store-project store '((= ?y (+ ?x 1)) (>= ?x 3) (<= ?x 2)) '(?y)))
               '(((<= 0 -1)) :infeasible)))))

;;; Subsumption of constraint lists

(deftest store-subsumes-p-answers
  (let ((store (exact-store)))
    (ok (equal (multiple-value-list
                (store-subsumes-p store '((>= ?x 0) (<= ?x 10)) '((>= ?x 2) (<= ?x 3))))
               '(t t)))
    (ok (equal (multiple-value-list
                (store-subsumes-p store '((>= ?x 2) (<= ?x 3)) '((>= ?x 0) (<= ?x 10))))
               '(nil t)))
    ;; no constraint is the most general
    (ok (equal (multiple-value-list (store-subsumes-p store '() '((>= ?x 2)))) '(t t)))
    (ok (equal (multiple-value-list (store-subsumes-p store '((>= ?x 2)) '())) '(nil t)))
    ;; constraints that cannot hold are below everything
    (ok (equal (multiple-value-list (store-subsumes-p store '((>= ?x 100)) '((>= ?x 1) (<= ?x 0)))) '(t t)))
    (ok (equal (multiple-value-list
                (store-subsumes-p store '((<= (+ ?x ?y) 10)) '((<= ?x 4) (<= ?y 6))))
               '(t t)))
    (ok (equal (multiple-value-list
                (store-subsumes-p store '((<= (+ ?x ?y) 10)) '((<= ?x 4) (<= ?y 7))))
               '(nil t)))))

;;; Bounds

(deftest store-bounds-answers
  (let ((store (exact-store)))
    (ok (equal (multiple-value-list (store-bounds store '((>= ?w 200) (<= ?w 320)) '?w)) '(200 320 :bounds)))
    (ok (equal (multiple-value-list (store-bounds store '((>= ?w 200) (<= ?w 320)) '(- 1000 (* 3 ?w))))
               '(40 400 :bounds)))
    (ok (equal (multiple-value-list (store-bounds store '((>= ?w 200)) '?w)) '(200 nil :bounds)))
    ;; an expression over a variable the constraints do not mention
    (ok (equal (multiple-value-list (store-bounds store '((>= ?w 200)) '?v)) '(nil nil :bounds)))
    (ok (equal (multiple-value-list (store-bounds store '() 7)) '(7 7 :bounds)))
    (ok (equal (multiple-value-list (store-bounds store '((>= ?w 3) (<= ?w 2)) '?w)) '(nil nil :infeasible)))
    (ok (equal (multiple-value-list (store-bounds store '((<= (* 3 ?x) 1) (>= ?x 0)) '?x)) '(0 1/3 :bounds)))))

;;; Samples

(deftest store-sample-answers
  (let ((store (exact-store)))
    (multiple-value-bind (values status) (store-sample store '((>= ?x 1) (<= (+ ?x ?y) 5) (>= ?y 2)))
      (ok (eq status :sample))
      (ok (equal (mapcar #'car values) '(?x ?y)))
      (let ((x (cdr (assoc '?x values))) (y (cdr (assoc '?y values))))
        (ok (and (rationalp x) (rationalp y)))
        (ok (and (>= x 1) (>= y 2) (<= (+ x y) 5)))))
    (ok (equal (multiple-value-list (store-sample store '((>= ?x 3) (<= ?x 2)))) '(nil :infeasible)))
    (ok (equal (multiple-value-list (store-sample store '())) '(nil :sample)))))

;;; Cores

(deftest store-core-answers
  (let ((store (exact-store)))
    (ok (equal (multiple-value-list (store-core store '((>= ?x 1) (<= ?x 2)))) '(nil nil)))
    (ok (equal (multiple-value-list (store-core store '())) '(nil nil)))
    ;; one core only: positions 1 and 3
    (ok (equal (multiple-value-list (store-core store '((<= ?y 7) (>= ?x 5) (>= ?y 0) (<= ?x 3))))
               '((1 3) t)))
    (ok (equal (multiple-value-list (store-core store '((>= ?x 0) (<= 2 1)))) '((1) t)))
    ;; three constraints, any two of which can hold
    (ok (equal (multiple-value-list
                (store-core store '((>= ?a 400) (<= ?z 0) (>= ?b 400) (<= (+ ?a ?b) 500))))
               '((0 2 3) t)))))

(deftest store-core-is-irreducible
  (let* ((store (exact-store))
         (constraints '((>= ?x 1) (<= ?y 7) (<= ?x 0) (<= ?x -1) (>= ?y 9)))
         (core (store-core store constraints)))
    (ok (equal core (sort (copy-list core) #'<)))
    (ok (every (lambda (i) (<= 0 i 4)) core))
    (let ((chosen (mapcar (lambda (i) (nth i constraints)) core)))
      (ok (equal (multiple-value-list (store-satisfiable-p store chosen)) '(nil t)))
      (ok (loop for c in chosen
                always (equal (multiple-value-list (store-satisfiable-p store (remove c chosen)))
                              '(t t)))))))

;;; Budgets

(deftest-parametrize store-questions-under-budget-zero-are-undecided
    ((question undecided)
     :rows (list (list (lambda (s &rest keys) (apply #'store-satisfiable-p s '((>= ?x 1) (<= ?x 2)) keys))
                       '(nil nil))
                 (list (lambda (s &rest keys) (apply #'store-entails-p s '((>= ?x 1)) '(>= ?x 0) keys))
                       '(nil nil nil))
                 (list (lambda (s &rest keys) (apply #'store-project s '((>= ?x 1) (<= ?x ?y)) '(?y) keys))
                       '(nil :budget))
                 (list (lambda (s &rest keys) (apply #'store-subsumes-p s '((>= ?x 0)) '((>= ?x 1)) keys))
                       '(nil nil))
                 (list (lambda (s &rest keys) (apply #'store-bounds s '((>= ?x 1) (<= ?x 2)) '?x keys))
                       '(nil nil :budget))
                 (list (lambda (s &rest keys) (apply #'store-sample s '((>= ?x 1) (<= ?x 2)) keys))
                       '(nil :budget))))
  ;; the :budget argument
  (ok (equal (multiple-value-list (funcall question (exact-store) :budget 0)) undecided))
  ;; the store's own budget is the default
  (ok (equal (multiple-value-list (funcall question (exact-store 0))) undecided))
  ;; and the argument wins over it
  (ok (not (equal (multiple-value-list (funcall question (exact-store 0) :budget 100000)) undecided)))
  ;; optimize-protocol's condition passes through, with its STORE-VALUE
  (multiple-value-bind (values signals)
      (call-with-optimize-budget (lambda () (funcall question (exact-store) :budget 0)) 100000)
    (ok (plusp signals))
    (ok (equal values (multiple-value-list (funcall question (exact-store)))))))

(deftest a-budget-that-is-enough-is-not-reported
  (multiple-value-bind (values signals)
      (call-with-optimize-budget
       (lambda () (store-project (exact-store) '((<= 200 ?wa) (<= ?wa 320) (>= ?wb 100) (<= (+ ?wa ?wb 8) ?t))
                                 '(?t) :budget 100000))
       nil)
    (ok (zerop signals))
    (ok (equal values '(((>= ?t 308)) :projected)))))

;;; The conditions of optimize-protocol pass through

(defclass inexact-backend () ()
  (:documentation "An optimize-protocol backend that does not declare :EXACT. It is never asked to solve."))

(defmethod op:backend-capabilities ((backend inexact-backend)) (list :linear))

(deftest optimize-no-backend-passes-through
  (let ((op:*optimize-backend* nil))
    (ok (signals (setf *sink* (store-satisfiable-p (make-store) '((>= ?x 1)))) 'op:optimize-no-backend))
    (ok (signals (setf *sink* (store-project (make-store) '((>= ?x 1)) '(?x))) 'op:optimize-no-backend))
    ;; with USE-BACKEND
    (ok (equal (multiple-value-list
                (handler-bind ((op:optimize-no-backend (lambda (c) (op:use-backend (simplex) c))))
                  (store-bounds (make-store) '((>= ?x 1) (<= ?x 2)) '?x)))
               '(1 2 :bounds)))))

(deftest the-default-optimize-backend-is-read-when-asked
  ;; a store made with no backend uses *OPTIMIZE-BACKEND* as it is at the question
  (let* ((op:*optimize-backend* nil)
         (store (make-store)))
    (let ((op:*optimize-backend* (simplex)))
      (ok (equal (multiple-value-list (store-bounds store '((>= ?x 1) (<= ?x 2)) '?x)) '(1 2 :bounds))))))

(deftest optimize-unsupported-passes-through
  (let ((store (make-store :backend (make-instance 'inexact-backend))))
    (ok (signals (setf *sink* (store-project store '((>= ?x 1)) '(?x))) 'op:optimize-unsupported))
    (ok (signals (setf *sink* (store-entails-p store '((>= ?x 1)) '(>= ?x 0))) 'op:optimize-unsupported))
    (ok (signals (setf *sink* (store-bounds store '((>= ?x 1)) '?x)) 'op:optimize-unsupported))
    (ok (equal (handler-case (progn (setf *sink* (store-bounds store '((>= ?x 1)) '?x)) :no-error)
                 (op:optimize-unsupported (c) (op:optimize-unsupported-missing c)))
               '(:exact)))
    ;; with USE-BACKEND
    (ok (equal (multiple-value-list
                (handler-bind ((op:optimize-unsupported (lambda (c) (op:use-backend (simplex) c))))
                  (store-project store '((>= ?x 1) (<= ?x ?y)) '(?y))))
               '(((>= ?y 1)) :projected)))))
