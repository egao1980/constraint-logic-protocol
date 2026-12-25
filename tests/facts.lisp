(in-package #:constraint-logic-protocol/tests)

;;; Constrained facts: the data, equality and order, the canonical form, covering, bounds and samples.

(deftest constrained-fact-is-data
  ;; MAKE-CONSTRAINED-FACT checks nothing and asks no store: constraints that cannot hold are kept
  (let ((f (make-constrained-fact '(p ?x a) '((>= ?x 3) (<= ?x 2)))))
    (ok (typep f 'constrained-fact))
    (ok (equal (constrained-fact-pattern f) '(p ?x a)))
    (ok (equal (constrained-fact-constraints f) '((>= ?x 3) (<= ?x 2))))))

(deftest constrained-fact-variables-by-first-occurrence
  (ok (equal (constrained-fact-variables (fact '(p ?y 3 ?x ?y))) '(?y ?x)))
  (ok (equal (constrained-fact-variables (fact '(fits nav left ?w) '(>= ?w 200))) '(?w)))
  (ok (null (constrained-fact-variables (fact '(p a 1 "s" :k))))))

(deftest constrained-fact-ground-p-is-about-the-pattern
  (ok (constrained-fact-ground-p (fact '(p a 1))))
  (ok (constrained-fact-ground-p (fact '(p))))
  (ng (constrained-fact-ground-p (fact '(p ?x))))
  (ng (constrained-fact-ground-p (fact '(p a ?x) '(>= ?x 0)))))

;;; Equality up to the names of the variables

(deftest constrained-fact=-ignores-names
  (ok (constrained-fact= (fact '(p ?x) '(>= ?x 1)) (fact '(p ?y) '(>= ?y 1))))
  (ok (constrained-fact= (fact '(q ?x ?y) '(<= (+ (* 1 ?x) (* 1 ?y)) 10))
                         (fact '(q ?a ?b) '(<= (+ (* 1 ?a) (* 1 ?b)) 10))))
  ;; the names may be swapped between the two
  (ok (constrained-fact= (fact '(q ?x ?y) '(>= ?x 0) '(<= ?y 5))
                         (fact '(q ?y ?x) '(>= ?y 0) '(<= ?x 5))))
  (ok (constrained-fact= (fact '(p a 1)) (fact '(p a 1))))
  (ok (constrained-fact= (fact '(p ?x ?x)) (fact '(p ?z ?z)))))

(deftest constrained-fact=-tells-facts-apart
  (ng (constrained-fact= (fact '(p ?x) '(>= ?x 1)) (fact '(p ?x) '(>= ?x 2))))
  (ng (constrained-fact= (fact '(p ?x) '(>= ?x 1)) (fact '(p ?x))))
  (ng (constrained-fact= (fact '(p ?x ?y)) (fact '(p ?x ?x))))
  (ng (constrained-fact= (fact '(p ?x)) (fact '(q ?x))))
  (ng (constrained-fact= (fact '(p a)) (fact '(p b))))
  (ng (constrained-fact= (fact '(p ?x)) (fact '(p 1))))
  ;; the same constraint on the other variable is another fact
  (ng (constrained-fact= (fact '(q ?x ?y) '(>= ?x 0)) (fact '(q ?x ?y) '(>= ?y 0))))
  (ng (constrained-fact= (fact '(q ?x ?y) '(<= (+ (* 1 ?x) (* -1 ?y)) 0))
                         (fact '(q ?a ?b) '(<= (+ (* 1 ?b) (* -1 ?a)) 0)))))

;;; The order

(defun order-sample ()
  (list (fact '(p 1))
        (fact '(p 2))
        (fact '(p a))
        (fact '(p ?x))
        (fact '(p ?x) '(<= ?x 5))
        (fact '(p ?x) '(>= ?x 1))
        (fact '(p ?x) '(>= ?x 1) '(<= ?x 5))
        (fact '(p ?x) '(>= ?x 2))
        (fact '(q 0))
        (fact '(q ?x ?y) '(<= ?x 3))
        (fact '(q ?x ?y) '(<= ?x ?y))
        (fact '(q ?x ?y) '(<= ?x (+ ?y 1)))))

(deftest constrained-fact<-is-a-strict-total-order-up-to-names
  (let ((sample (order-sample)))
    ;; exactly one of a < b, b < a, a = b
    (ok (loop for a in sample
              always (loop for b in sample
                           always (= 1 (count-if #'identity
                                                 (list (constrained-fact< a b)
                                                       (constrained-fact< b a)
                                                       (constrained-fact= a b)))))))
    ;; transitive
    (ok (loop for a in sample
              always (loop for b in sample
                           always (loop for c in sample
                                        always (or (not (and (constrained-fact< a b) (constrained-fact< b c)))
                                                   (constrained-fact< a c))))))))

(deftest constrained-fact<-does-not-depend-on-names
  (let ((sample (order-sample))
        (renamed (mapcar (lambda (f)
                           (make-constrained-fact (sublis '((?x . ?zz) (?y . ?aa)) (constrained-fact-pattern f))
                                                  (sublis '((?x . ?zz) (?y . ?aa)) (constrained-fact-constraints f))))
                         (order-sample))))
    (ok (loop for a in sample for ra in renamed
              always (loop for b in sample for rb in renamed
                           always (and (eq (and (constrained-fact< a b) t) (and (constrained-fact< ra rb) t))
                                       (eq (and (constrained-fact< a b) t) (and (constrained-fact< a rb) t))))))))

(deftest constrained-fact<-orders-by-pattern-first
  ;; the patterns, variables renamed by first occurrence, by LOGIC-PROTOCOL:FACT<
  (ok (constrained-fact< (fact '(p 1)) (fact '(p 2))))
  (ok (constrained-fact< (fact '(p 2)) (fact '(q 0))))
  (ok (constrained-fact< (fact '(p ?x) '(>= ?x 9)) (fact '(q ?x) '(>= ?x 0))))
  (ok (eq (and (constrained-fact< (fact '(p 1)) (fact '(p a))) t) (and (lp:fact< '(p 1) '(p a)) t)))
  (ng (constrained-fact< (fact '(p 2)) (fact '(p 1))))
  (ng (constrained-fact< (fact '(p 1)) (fact '(p 1)))))

(deftest constrained-fact<-orders-equal-patterns-by-their-constraints
  ;; a proper prefix first
  (ok (constrained-fact< (fact '(p ?x)) (fact '(p ?x) '(>= ?x 1))))
  (ok (constrained-fact< (fact '(p ?x) '(>= ?x 1)) (fact '(p ?x) '(>= ?x 1) '(<= ?x 5))))
  ;; rationals by value
  (ok (constrained-fact< (fact '(p ?x) '(>= ?x 1)) (fact '(p ?x) '(>= ?x 2))))
  (ok (constrained-fact< (fact '(p ?x) '(>= ?x -3)) (fact '(p ?x) '(>= ?x 1/2))))
  (ok (constrained-fact< (fact '(p ?x) '(>= ?x 1) '(<= ?x 5)) (fact '(p ?x) '(>= ?x 1) '(<= ?x 6))))
  ;; symbols by name: <= is before >=
  (ok (constrained-fact< (fact '(p ?x) '(<= ?x 5)) (fact '(p ?x) '(>= ?x 1))))
  ;; a rational before a symbol before a list
  (ok (constrained-fact< (fact '(q ?x ?y) '(<= ?x 3)) (fact '(q ?x ?y) '(<= ?x ?y))))
  (ok (constrained-fact< (fact '(q ?x ?y) '(<= ?x ?y)) (fact '(q ?x ?y) '(<= ?x (+ ?y 1)))))
  (ok (constrained-fact< (fact '(q ?x ?y) '(<= ?x 3)) (fact '(q ?x ?y) '(<= ?x (+ ?y 1)))))
  (ng (constrained-fact< (fact '(p ?x) '(>= ?x 2)) (fact '(p ?y) '(>= ?y 1)))))

;;; The canonical form

(defun canonical (pattern constraints &rest keys)
  "(pattern constraint...) of the canonical fact and the status, on an exact store unless KEYS say otherwise."
  (multiple-value-bind (fact status)
      (apply #'canonical-fact pattern constraints (if (member :store keys) keys (list* :store (exact-store) keys)))
    (values (fact-form fact) status)))

(defmacro canonical-is (pattern constraints expected-pattern &rest expected-constraints)
  `(multiple-value-bind (form status) (canonical ',pattern ',constraints)
     (ok (eq status :fact))
     (ok (equal form '(,expected-pattern ,@expected-constraints)))))

(deftest canonical-bounds-are-written-lower-then-upper
  (canonical-is (fits nav left ?w) ((<= 200 ?w) (<= ?w 320))
                (fits nav left ?w) (>= ?w 200) (<= ?w 320))
  (canonical-is (p ?x) ((<= ?x 9) (>= ?x 1))
                (p ?x) (>= ?x 1) (<= ?x 9))
  (canonical-is (p ?x) ((<= ?x 9))
                (p ?x) (<= ?x 9)))

(deftest canonical-result-is-a-constrained-fact
  (let ((f (canonical-fact '(p ?x) '((>= ?x 0)) :store (exact-store))))
    (ok (typep f 'constrained-fact))
    (ok (equal (constrained-fact-variables f) '(?x)))))

(deftest canonical-eliminates-variables-that-are-not-in-the-pattern
  ;; ?wa in [200, 320], ?wb >= 100, ?wa + ?wb + 8 <= ?t: the least ?t is 200 + 100 + 8
  (canonical-is (p ?t) ((>= ?wa 200) (<= ?wa 320) (>= ?wb 100) (<= (+ ?wa ?wb 8) ?t))
                (p ?t) (>= ?t 308))
  ;; nothing is left to say about a pattern with no variable
  (canonical-is (ok a) ((>= ?x 0) (<= ?x 1))
                (ok a)))

(deftest canonical-drops-constraints-that-follow-from-the-others
  (canonical-is (p ?x) ((>= ?x 0) (>= ?x 1) (<= ?x 9) (<= (* 2 ?x) 30))
                (p ?x) (>= ?x 1) (<= ?x 9)))

(deftest canonical-replaces-a-fixed-variable-by-its-number
  (canonical-is (n ?y) ((= ?y (+ 3 1)))
                (n 4))
  (canonical-is (p ?x ?y) ((>= ?x 2) (<= ?x 2) (>= ?y ?x))
                (p 2 ?y) (>= ?y 2))
  ;; fixed through a variable that is eliminated
  (canonical-is (n ?y) ((= ?y (+ ?x 1)) (= (* 2 ?x) 5))
                (n 7/2))
  ;; every variable fixed: a ground fact
  (canonical-is (p ?x ?y a) ((= (+ ?x ?y) 10) (= (- ?x ?y) 2))
                (p 6 4 a)))

(deftest canonical-merges-variables-that-are-always-equal
  ;; the one that occurs first stays
  (canonical-is (p ?x ?y) ((= ?x ?y) (>= ?y 0))
                (p ?x ?x) (>= ?x 0))
  (canonical-is (p ?y ?x) ((= ?x ?y) (>= ?x 0))
                (p ?y ?y) (>= ?y 0))
  (canonical-is (p ?x ?y ?z) ((= ?x ?z) (= ?y ?z))
                (p ?x ?x ?x))
  ;; equal by two inequalities
  (canonical-is (p ?a ?b) ((<= ?a ?b) (<= ?b ?a))
                (p ?a ?a))
  ;; equal through an eliminated variable
  (canonical-is (p ?a ?b) ((= ?a (+ ?m 1)) (= ?b (+ ?m 1)) (<= ?m 4))
                (p ?a ?a) (<= ?a 5))
  ;; equal because both are the same expression of the others
  (canonical-is (p ?x ?y ?w ?u) ((= ?x (+ ?w ?u)) (= ?y (+ ?w ?u)))
                (p ?x ?x ?w ?u) (= (+ (* 1 ?x) (* -1 ?w) (* -1 ?u)) 0)))

(deftest canonical-fixes-and-merges-together
  (canonical-is (p ?x ?y ?z) ((= ?x ?y) (= ?z 3) (<= ?x ?z))
                (p ?x ?x 3) (<= ?x 3)))

(deftest canonical-keeps-the-names-of-the-other-variables
  (canonical-is (q ?x ?y) ((<= (+ ?x ?y) 10) (>= ?x 0) (>= ?y 0))
                (q ?x ?y) (>= ?x 0) (>= ?y 0) (<= (+ (* 1 ?x) (* 1 ?y)) 10))
  (canonical-is (q ?height ?width) ((<= ?height ?width))
                (q ?height ?width) (<= (+ (* 1 ?height) (* -1 ?width)) 0)))

(deftest canonical-constraints-follow-the-first-occurrence-order
  ;; the same set with the variables in the other order of the pattern is written in that order
  (canonical-is (q ?y ?x) ((<= (+ ?x 1) ?y) (<= ?y 5))
                (q ?y ?x) (<= ?y 5) (<= (+ (* -1 ?y) (* 1 ?x)) -1))
  (canonical-is (q ?x ?y) ((<= (+ ?x 1) ?y) (<= ?y 5))
                (q ?x ?y) (<= ?y 5) (<= (+ (* 1 ?x) (* -1 ?y)) -1)))

(deftest canonical-without-constraints-is-the-pattern
  ;; and no store is asked: there is no optimize backend here
  (let ((op:*optimize-backend* nil) (*constraint-store* nil))
    (multiple-value-bind (f status) (canonical-fact '(p ?x ?x a ?y) '())
      (ok (eq status :fact))
      (ok (equal (fact-form f) '((p ?x ?x a ?y)))))
    (multiple-value-bind (f status) (canonical-fact '(p a 1) '())
      (ok (eq status :fact))
      (ok (equal (fact-form f) '((p a 1)))))))

(deftest canonical-reads-floats-exactly
  (canonical-is (p ?x) ((<= ?x 0.5) (>= ?x 0.25))
                (p ?x) (>= ?x 1/4) (<= ?x 1/2))
  (multiple-value-bind (f status) (canonical-fact '(p 1.5 ?x) '() :store (exact-store))
    (ok (eq status :fact))
    (ok (equal (fact-form f) '((p 3/2 ?x))))))

(deftest canonical-ground-constraints
  (canonical-is (p 1) ((<= 3 5))
                (p 1))
  (multiple-value-bind (form status) (canonical '(p 1) '((<= 5 3)))
    (ok (null form))
    (ok (eq status :infeasible))))

(deftest-parametrize canonical-of-constraints-that-cannot-hold
    ((pattern constraints)
     :rows '(((p ?x) ((>= ?x 3) (<= ?x 2)))
             ((p ?x ?y) ((<= (+ ?x 1) ?y) (<= ?y ?x)))
             ((p a) ((= ?z 1) (= ?z 2)))
             ;; a non-number where a number is needed
             ((p ?x) ((<= foo ?x)))
             ((p ?x) ((>= ?x 0) (= ?x "wide")))
             ((p a) ((<= (+ 1 :k) 5)))))
  (multiple-value-bind (form status) (canonical pattern constraints)
    (ok (null form))
    (ok (eq status :infeasible))))

(deftest canonical-is-idempotent
  (dolist (case '(((q ?x ?y) ((<= (+ ?x ?y) 10) (>= ?x 0) (>= ?y 0)))
                  ((p ?x ?y ?z) ((= ?x ?y) (= ?z 3) (<= ?x ?z)))
                  ((p ?t) ((>= ?wa 200) (<= ?wa 320) (>= ?wb 100) (<= (+ ?wa ?wb 8) ?t)))
                  ((r ?a ?b ?c) ((<= ?a ?b) (<= ?b ?c) (<= (+ ?a ?b ?c) 7) (>= ?a -1)))))
    (let* ((store (exact-store))
           (once (canonical-fact (first case) (second case) :store store))
           (twice (canonical-fact (constrained-fact-pattern once) (constrained-fact-constraints once)
                                  :store store)))
      (ok (equal (fact-form once) (fact-form twice))))))

(deftest canonical-facts-of-one-set-are-equal
  ;; two canonical facts with the same pattern have EQUAL constraints exactly when they stand for the same
  ;; ground atoms
  (flet ((constraints (pattern constraints)
           (constrained-fact-constraints (canonical-fact pattern constraints :store (exact-store)))))
    (ok (equal (constraints '(q ?x ?y) '((>= (- ?y ?x) 1) (<= ?y 5)))
               (constraints '(q ?x ?y) '((<= (+ ?x 1) ?y) (<= (* 2 ?y) 10) (<= ?x 100)))))
    (ok (equal (constraints '(q ?x ?y) '((>= ?x 0) (>= ?y 0) (<= (+ ?x ?y) 4)))
               (constraints '(q ?x ?y) '((<= (* 1/2 (+ ?x ?y)) 2) (>= (* 3 ?y) 0) (>= ?x 0) (<= ?x 4) (<= ?y 7)))))
    (ng (equal (constraints '(q ?x ?y) '((>= ?x 0) (>= ?y 0) (<= (+ ?x ?y) 4)))
               (constraints '(q ?x ?y) '((>= ?x 0) (>= ?y 0) (<= (+ ?x ?y) 5)))))))

(deftest canonical-uses-the-default-store
  (let ((*constraint-store* nil)
        (op:*optimize-backend* (simplex)))
    (multiple-value-bind (f status) (canonical-fact '(p ?x) '((<= 1 ?x)))
      (ok (eq status :fact))
      (ok (equal (fact-form f) '((p ?x) (>= ?x 1))))))
  (let ((*constraint-store* (exact-store))
        (op:*optimize-backend* nil))
    (ok (equal (fact-form (canonical-fact '(p ?x) '((<= 1 ?x)))) '((p ?x) (>= ?x 1))))))

(deftest canonical-under-a-budget
  ;; the store's answer :budget is the answer; nothing is guessed
  (multiple-value-bind (form status) (canonical '(p ?x) '((>= ?x 0) (<= ?x 1)) :budget 0)
    (ok (null form))
    (ok (eq status :budget)))
  ;; the store's own budget is the default
  (multiple-value-bind (form status) (canonical '(p ?x) '((>= ?x 0) (<= ?x 1)) :store (exact-store 0))
    (ok (null form))
    (ok (eq status :budget)))
  ;; optimize-protocol's condition passes through with its STORE-VALUE
  (multiple-value-bind (values signals)
      (call-with-optimize-budget
       (lambda () (canonical '(p ?x) '((>= ?x 0) (<= ?x 1)) :budget 0))
       1000)
    (ok (plusp signals))
    (ok (equal values '(((p ?x) (>= ?x 0) (<= ?x 1)) :fact)))))

(deftest canonical-passes-optimize-no-backend-through
  (let ((*constraint-store* nil) (op:*optimize-backend* nil))
    (ok (signals (setf *sink* (canonical-fact '(p ?x) '((>= ?x 0)))) 'op:optimize-no-backend))
    ;; with its restart
    (ok (equal (fact-form (handler-bind ((op:optimize-no-backend
                                           (lambda (c) (op:use-backend (simplex) c))))
                            (canonical-fact '(p ?x) '((>= ?x 0)))))
               '((p ?x) (>= ?x 0))))))

;;; Covering

(defun covers (general specific &rest keys)
  "The two values of FACT-COVERS-P as a list, on an exact store unless KEYS say otherwise."
  (multiple-value-list
   (apply #'fact-covers-p general specific (if (member :store keys) keys (list* :store (exact-store) keys)))))

(defparameter *nav-left* '((fits nav left ?w) (>= ?w 200) (<= ?w 320)))

(defun nav-left () (apply #'fact *nav-left*))

(deftest a-wider-range-covers-a-narrower-one
  (ok (equal (covers (nav-left) (fact '(fits nav left ?w) '(>= ?w 250) '(<= ?w 300))) '(t t)))
  (ok (equal (covers (fact '(fits nav left ?w) '(>= ?w 250) '(<= ?w 300)) (nav-left)) '(nil t)))
  ;; a fact covers itself, whatever the names
  (ok (equal (covers (nav-left) (fact '(fits nav left ?v) '(>= ?v 200) '(<= ?v 320))) '(t t)))
  ;; overlapping ranges cover neither way
  (ok (equal (covers (nav-left) (fact '(fits nav left ?w) '(>= ?w 300) '(<= ?w 400))) '(nil t)))
  (ok (equal (covers (fact '(fits nav left ?w) '(>= ?w 300) '(<= ?w 400)) (nav-left)) '(nil t))))

(deftest covering-a-ground-fact
  (ok (equal (covers (nav-left) (fact '(fits nav left 250))) '(t t)))
  (ok (equal (covers (nav-left) (fact '(fits nav left 200))) '(t t)))
  (ok (equal (covers (nav-left) (fact '(fits nav left 320))) '(t t)))
  (ok (equal (covers (nav-left) (fact '(fits nav left 641/2))) '(nil t)))
  (ok (equal (covers (nav-left) (fact '(fits nav left 150))) '(nil t)))
  (ok (equal (covers (nav-left) (fact '(fits nav right 250))) '(nil t)))
  ;; a variable stands for numbers only
  (ok (equal (covers (nav-left) (fact '(fits nav left wide))) '(nil t)))
  (ok (equal (covers (fact '(p ?x)) (fact '(p a))) '(nil t)))
  (ok (equal (covers (fact '(p ?x)) (fact '(p "5"))) '(nil t)))
  (ok (equal (covers (fact '(p ?x)) (fact '(p 5))) '(t t))))

(deftest ground-facts-cover-only-themselves
  (ok (equal (covers (fact '(p a 1)) (fact '(p a 1))) '(t t)))
  (ok (equal (covers (fact '(p a 1)) (fact '(p a 2))) '(nil t)))
  (ok (equal (covers (fact '(p a 1)) (fact '(p b 1))) '(nil t)))
  ;; a ground fact covers no fact with a variable
  (ok (equal (covers (fact '(p a 1)) (fact '(p a ?x) '(>= ?x 1))) '(nil t))))

(deftest covering-needs-the-same-relation-and-arity
  (ok (equal (covers (fact '(p ?x)) (fact '(q 1))) '(nil t)))
  (ok (equal (covers (fact '(p ?x)) (fact '(p 1 2))) '(nil t)))
  (ok (equal (covers (fact '(p ?x ?y)) (fact '(p 1))) '(nil t))))

(deftest covering-with-repeated-variables
  ;; (p ?x ?x) is the diagonal
  (ok (equal (covers (fact '(p ?a ?b)) (fact '(p ?x ?x))) '(t t)))
  (ok (equal (covers (fact '(p ?x ?x)) (fact '(p ?a ?b))) '(nil t)))
  (ok (equal (covers (fact '(p ?x ?x)) (fact '(p 3 3))) '(t t)))
  (ok (equal (covers (fact '(p ?x ?x)) (fact '(p 3 4))) '(nil t)))
  (ok (equal (covers (fact '(p ?a ?b) '(<= (+ (* 1 ?a) (* -1 ?b)) 0)) (fact '(p ?x ?x))) '(t t)))
  (ok (equal (covers (fact '(p ?a ?b) '(<= (+ (* 1 ?a) (* -1 ?b)) -1)) (fact '(p ?x ?x))) '(nil t))))

(deftest covering-replaces-all-variables-at-once
  ;; the two facts use the same names for different positions
  (let ((general (fact '(p ?x ?y) '(<= (+ (* 1 ?x) (* -1 ?y)) 0))))        ; first <= second
    ;; first + 1 <= second
    (ok (equal (covers general (fact '(p ?y ?x) '(<= (+ (* 1 ?y) (* -1 ?x)) -1))) '(t t)))
    ;; second + 1 <= first
    (ok (equal (covers general (fact '(p ?y ?x) '(<= (+ (* -1 ?y) (* 1 ?x)) -1))) '(nil t)))))

(deftest covering-a-number-in-the-place-of-a-variable
  (let ((general (fact '(q ?x ?y) '(>= ?x 0) '(>= ?y 0) '(<= (+ (* 1 ?x) (* 1 ?y)) 10))))
    (ok (equal (covers general (fact '(q 3 ?y) '(>= ?y 0) '(<= ?y 7))) '(t t)))
    (ok (equal (covers general (fact '(q 3 ?y) '(>= ?y 0) '(<= ?y 8))) '(nil t)))
    (ok (equal (covers general (fact '(q 3 7))) '(t t)))
    (ok (equal (covers general (fact '(q 3 8))) '(nil t)))
    (ok (equal (covers general (fact '(q -1 2))) '(nil t)))))

(deftest covering-by-a-fact-without-constraints-asks-no-store
  (let ((op:*optimize-backend* nil) (*constraint-store* nil))
    (ok (equal (multiple-value-list (fact-covers-p (fact '(p ?x a)) (fact '(p ?y a) '(>= ?y 0)))) '(t t)))
    (ok (equal (multiple-value-list (fact-covers-p (fact '(p 1 a)) (fact '(p 1 a)))) '(t t)))
    (ok (equal (multiple-value-list (fact-covers-p (fact '(p 1 a)) (fact '(p 2 a)))) '(nil t)))))

(deftest covering-under-a-budget-is-undecided
  (ok (equal (covers (nav-left) (fact '(fits nav left ?w) '(>= ?w 250) '(<= ?w 300)) :budget 0) '(nil nil)))
  (ok (equal (covers (nav-left) (fact '(fits nav left ?w) '(>= ?w 250) '(<= ?w 300)) :store (exact-store 0))
             '(nil nil)))
  (multiple-value-bind (values signals)
      (call-with-optimize-budget
       (lambda () (fact-covers-p (nav-left) (fact '(fits nav left ?w) '(>= ?w 250) '(<= ?w 300))
                                 :store (exact-store) :budget 0))
       1000)
    (ok (plusp signals))
    (ok (equal values '(t t)))))

;;; Bounds

(defun bounds (fact expression &rest keys)
  (multiple-value-list
   (apply #'fact-bounds fact expression (if (member :store keys) keys (list* :store (exact-store) keys)))))

(deftest fact-bounds-of-a-variable
  (ok (equal (bounds (nav-left) '?w) '(200 320 :bounds)))
  (ok (equal (bounds (fact '(p ?x) '(>= ?x 0)) '?x) '(0 nil :bounds)))
  (ok (equal (bounds (fact '(p ?x) '(<= ?x 1/3)) '?x) '(nil 1/3 :bounds)))
  ;; a variable with no constraint takes every number
  (ok (equal (bounds (fact '(p ?x)) '?x) '(nil nil :bounds))))

(deftest fact-bounds-of-an-expression
  (ok (equal (bounds (nav-left) '(+ (* 2 ?w) 1)) '(401 641 :bounds)))
  (ok (equal (bounds (nav-left) '(- ?w)) '(-320 -200 :bounds)))
  (ok (equal (bounds (nav-left) 5) '(5 5 :bounds)))
  (ok (equal (bounds (fact '(p a 1)) 5) '(5 5 :bounds)))
  (let ((triangle (fact '(q ?x ?y) '(>= ?x 0) '(>= ?y 0) '(<= (+ (* 1 ?x) (* 1 ?y)) 10))))
    (ok (equal (bounds triangle '(+ ?x ?y)) '(0 10 :bounds)))
    (ok (equal (bounds triangle '(- ?x ?y)) '(-10 10 :bounds)))
    (ok (equal (bounds triangle '(+ ?x (* 2 ?y))) '(0 20 :bounds)))
    (ok (equal (bounds triangle '?y) '(0 10 :bounds)))))

(deftest fact-bounds-under-a-budget
  (ok (equal (bounds (nav-left) '?w :budget 0) '(nil nil :budget)))
  (ok (equal (bounds (nav-left) '?w :store (exact-store 0)) '(nil nil :budget))))

;;; Samples

(deftest fact-sample-of-a-ground-fact-is-its-pattern
  (let ((op:*optimize-backend* nil) (*constraint-store* nil))
    (ok (equal (multiple-value-list (fact-sample (fact '(p a 1)))) '((p a 1) :sample)))))

(deftest fact-sample-is-a-ground-atom-of-the-fact
  (multiple-value-bind (atom status) (fact-sample (nav-left) :store (exact-store))
    (ok (eq status :sample))
    (ok (equal (butlast atom) '(fits nav left)))
    (ok (= 4 (length atom)))
    (ok (and (rationalp (fourth atom)) (<= 200 (fourth atom) 320))))
  (multiple-value-bind (atom status)
      (fact-sample (fact '(q ?x a ?y ?x) '(>= ?x 1) '(>= ?y 2) '(<= (+ (* 1 ?x) (* 1 ?y)) 10)) :store (exact-store))
    (ok (eq status :sample))
    (destructuring-bind (q x a y x2) atom
      (ok (and (eq q 'q) (eq a 'a)))
      (ok (and (rationalp x) (rationalp y) (eql x x2)))
      (ok (and (>= x 1) (>= y 2) (<= (+ x y) 10)))))
  ;; a variable with no constraint gets some number
  (multiple-value-bind (atom status) (fact-sample (fact '(p ?x b)) :store (exact-store))
    (ok (eq status :sample))
    (ok (and (= 3 (length atom)) (rationalp (second atom)) (eq (third atom) 'b)))))

(deftest fact-sample-under-a-budget
  (ok (equal (multiple-value-list (fact-sample (nav-left) :store (exact-store) :budget 0)) '(nil :budget)))
  (ok (equal (multiple-value-list (fact-sample (nav-left) :store (exact-store 0))) '(nil :budget))))
