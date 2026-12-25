(in-package #:constraint-logic-protocol/tests)

;;; CL3: integer and Boolean variables. What the protocol decides alone: the reading of kind declarations, the
;;; canonical form of a fact with integer variables, covering, and programs on the stand-in backend. Expected
;;; values are worked by hand; where a set of points is compared, the points are counted one by one over a small
;;; grid (ATOMS-OF, of the conformance suite). The store is in kinds-store.lisp.

(eval-when (:compile-toplevel :load-toplevel :execute)
  (import '(constraint-logic-protocol/conformance:make-counting-backend
            constraint-logic-protocol/conformance:counting-backend-integer-searches
            constraint-logic-protocol/conformance:counting-backend-other-questions
            constraint-logic-protocol/conformance:kind-store
            constraint-logic-protocol/conformance:atoms-of
            constraint-logic-protocol/conformance:half-grid)))

(defun kinded-canonical (pattern constraints &rest keys)
  "(form status) of CANONICAL-FACT on an exact store."
  (multiple-value-bind (f status) (apply #'canonical-fact pattern constraints :store (exact-store) keys)
    (list (fact-form f) status)))

(defun same-atoms-p (fact pattern constraints values)
  "FACT has exactly the ground atoms of PATTERN where CONSTRAINTS, every variable ranging over VALUES."
  (let ((mine (atoms-of (constrained-fact-pattern fact) (constrained-fact-constraints fact) values))
        (theirs (atoms-of pattern constraints values)))
    (and theirs
         (subsetp mine theirs :test #'equal)
         (subsetp theirs mine :test #'equal))))

(defun counted (thunk)
  "Call THUNK with a store that counts on a backend that counts: the values of THUNK as a list, the number of
questions the store was asked, and the number of integer searches its backend was asked."
  (let* ((backend (make-counting-backend))
         (store (make-counting-store :inner (make-store :backend backend)))
         (values (multiple-value-list (funcall thunk store))))
    (values values (counting-store-calls store) (counting-backend-integer-searches backend))))

(defun relaxation (constraints)
  "CONSTRAINTS without their kinds: a Boolean keeps its bounds."
  (loop for c in constraints
        append (case (first c)
                 (:integer '())
                 (:boolean (list (list '>= (second c) 0) (list '<= (second c) 1)))
                 (t (list c)))))

;;; A scripted optimize-protocol backend: what an integer search answers is given by the test

(defclass scripted-optimize-backend ()
  ((inner :initform (simplex) :reader scripted-inner)
   (script :initarg :script :initform '() :accessor scripted-script)
   (searches :initform '() :accessor scripted-searches)
   (last-solution :initform nil :accessor scripted-last-solution))
  (:documentation "An exact simplex backend, but each integer search (BACKEND-SOLVE of a problem that requires
:INTEGER) takes the next entry of SCRIPT: :PASS asks the simplex backend, a status keyword answers that status
with nothing else, a function of the problem answers what it returns. With no entry left the simplex backend is
asked. SEARCHES records (objective budget) of each integer search, the latest first."))

(defun scripted-optimize-backend (&rest script)
  (make-instance 'scripted-optimize-backend :script script))

(defmethod op:backend-capabilities ((backend scripted-optimize-backend))
  (op:backend-capabilities (scripted-inner backend)))

(defmethod op:backend-solve ((backend scripted-optimize-backend) problem &key budget)
  (if (member :integer (op:problem-requirements problem))
      (let ((entry (if (scripted-script backend) (pop (scripted-script backend)) :pass)))
        (push (list (op:problem-objective problem) budget) (scripted-searches backend))
        (setf (scripted-last-solution backend)
              (cond ((eq entry :pass) (op:backend-solve (scripted-inner backend) problem :budget budget))
                    ((keywordp entry) (op:make-solution problem entry))
                    (t (funcall entry problem)))))
      (op:backend-solve (scripted-inner backend) problem :budget budget)))

(defmethod op:backend-implied-bounds ((backend scripted-optimize-backend) problem expression &key budget)
  (op:backend-implied-bounds (scripted-inner backend) problem expression :budget budget))

(defmethod op:backend-entails-p ((backend scripted-optimize-backend) problem constraint &key budget)
  (op:backend-entails-p (scripted-inner backend) problem constraint :budget budget))

(defmethod op:backend-project ((backend scripted-optimize-backend) problem variables &key budget)
  (op:backend-project (scripted-inner backend) problem variables :budget budget))

(defun stopped-with (values &optional bound)
  "A script entry: the search was stopped with the point VALUES, and with BOUND proven when it is given."
  (lambda (problem)
    (if bound
        (op:make-solution problem :feasible :values values :bound bound)
        (op:make-solution problem :feasible :values values))))

;;; D1: kinds are constraints

(deftest a-rule-declares-kinds-among-its-constraints
  (let* ((form '(rule (slot ?t ?b) :- (window ?lo ?hi)
                 (:where (:integer ?t) (>= ?t ?lo) (:boolean ?b) (<= ?t ?hi))))
         (rule (parse-rule form)))
    (ok (equal (rule-constraints rule) '((:integer ?t) (>= ?t ?lo) (:boolean ?b) (<= ?t ?hi))))
    (ok (equal (rule-form rule) form))
    (ok (equal (rule-form (parse-rule (rule-form rule))) form))
    ;; a declaration makes a head variable safe, as a constraint does
    (ok (typep (parse-rule '(rule (pick ?b) :- (item ?i) (:where (:boolean ?b)))) 'rule))
    (ok (eq :unsafe (syntax-reason (parse-rule '(rule (pick ?b) :- (item ?i))))))
    ;; a kind over a number is a constraint too
    (ok (equal (rule-constraints (parse-rule '(rule (p ?x) :- (q ?x) (:where (:integer 3) (:boolean ?x)))))
               '((:integer 3) (:boolean ?x))))))

(deftest-parametrize a-malformed-kind-declaration
    ((literal) :rows '(((:integer (+ ?x 1))) ((:integer ?x ?y)) ((:integer)) ((:boolean . ?x)) ((:boolean (?x)))
                       ((:integer . 1))))
  (let ((bad `(rule (p ?x) :- (q ?x ?y) (:where ,literal (>= ?x 0))))
        (good '(rule (p ?x) :- (q ?x ?y) (:where (:integer ?x) (>= ?x 0)))))
    ;; the form of the condition is what CL0 carries for a malformed :where argument: the rule, the constraints
    (ok (refused :malformed bad (parse-rule bad)))
    (ok (refused :malformed (list literal '(>= ?x 0)) (canonical-fact '(p ?x ?y) (list literal '(>= ?x 0)))))
    (ok (typep (parse-rule good) 'rule))
    (ok (eq :fact (nth-value 1 (canonical-fact '(p ?x ?y) '((:integer ?x) (>= ?x 0)) :store (exact-store)))))))

(deftest kinds-are-read-wherever-constraints-are-written
  (let ((program (stand-in-program :facts '((n 1) (:constrained (v ?x) (:integer ?x) (>= ?x 0) (<= ?x 5/2))))))
    (ok (equal (fact-forms (program-base-facts program))
               '(((n 1)) ((v ?x) (:integer ?x) (>= ?x 0) (<= ?x 2)))))
    (ok (refused :malformed '((:integer ?x 1)) (query program '(n ?x) :where '((:integer ?x 1)))))
    (ok (refused :malformed '((:boolean)) (assert-fact program '(n ?x) :where '((:boolean)))))
    (ok (refused :malformed '((:integer (?x))) (fact-bounds (fact '(p ?x) '(:integer (?x))) '?x)))
    (assert-fact program '(w ?b) :where '((:boolean ?b)))
    (update program :assert '((:constrained (u ?x) (:integer ?x) (>= (* 2 ?x) 1) (<= (* 2 ?x) 5))))
    (ok (null (set-exclusive-or (fact-forms (program-base-facts program))
                                '(((n 1)) ((u ?x) (:integer ?x) (>= ?x 1) (<= ?x 2))
                                  ((v ?x) (:integer ?x) (>= ?x 0) (<= ?x 2))
                                  ((w ?b) (:integer ?b) (>= ?b 0) (<= ?b 1)))
                                :test #'equal)))
    ;; retracting is by the canonical fact, whichever way it was written
    (retract-fact program '(w ?b) :where '((:integer ?b) (>= ?b 0) (<= (* 3 ?b) 4)))
    (ok (= 3 (length (program-base-facts program))))))

(deftest a-kind-over-a-constant
  ;; it holds for an integer (0 or 1 for a Boolean) and is gone; a float is read exactly
  (ok (equal (kinded-canonical '(p ?x) '((:integer 3) (>= ?x 1))) '(((p ?x) (>= ?x 1)) :fact)))
  (ok (equal (kinded-canonical '(p ?x) '((:boolean 1) (:boolean 0) (:integer -2) (:integer 2.0) (>= ?x 1)))
             '(((p ?x) (>= ?x 1)) :fact)))
  (ok (equal (kinded-canonical '(p a) '((:integer 7))) '(((p a)) :fact)))
  ;; it does not hold for another number, nor for what is not a number, and nothing is signalled
  (dolist (literal '((:integer 1/2) (:integer 2.5) (:boolean 2) (:boolean -1) (:boolean 1/2) (:integer a)
                     (:boolean a) (:integer "one")))
    (ok (equal (kinded-canonical '(p ?x) (list literal '(>= ?x 1))) '(nil :infeasible))))
  ;; no store is asked about it: what is left is asked as in 0.2.0
  (multiple-value-bind (values calls searches)
      (counted (lambda (store) (canonical-fact '(p ?x) '((:integer 2) (>= ?x 1)) :store store)))
    (ok (eq (second values) :fact))
    (ok (= 1 calls))
    (ok (zerop searches)))
  (multiple-value-bind (values calls)
      (counted (lambda (store) (canonical-fact '(p ?x) '((:integer 1/2) (>= ?x 1)) :store store)))
    (ok (equal values '(nil :infeasible)))
    (ok (zerop calls)))
  ;; a number that is not a finite real is :non-linear, as in a comparison
  (dolist (number (non-finite-numbers))
    (ok (refused :non-linear (list :integer number)
          (canonical-fact '(p ?x) (list (list :integer number) '(>= ?x 0)))))))

(deftest the-static-checks-do-not-read-kinds
  (let ((with (mapcar #'parse-rule
                      '((rule (slot ?t) :- (window ?lo ?hi) (:where (:integer ?t) (>= ?t ?lo) (<= ?t ?hi)))
                        (rule (count ?n) :- (count ?m) (:where (:integer ?n) (= ?n (+ ?m 1))))
                        (rule (pick ?b) :- (slot ?t) (:where (:boolean ?b) (>= ?b 0))))))
        (without (mapcar #'parse-rule
                         '((rule (slot ?t) :- (window ?lo ?hi) (:where (>= ?t ?lo) (<= ?t ?hi)))
                           (rule (count ?n) :- (count ?m) (:where (= ?n (+ ?m 1))))
                           (rule (pick ?b) :- (slot ?t) (:where (>= ?b 0))))))
        (facts '((window 1 2) (count 0))))
    (ok (equal (multiple-value-list (open-positions with facts))
               (multiple-value-list (open-positions without facts))))
    ;; counting up over the integers is not recognised: it needs a budget, as over the reals
    (ok (equal (multiple-value-list (check-termination with :facts facts)) '(:budget (count))))))

;;; D3: the canonical form

(deftest the-bounds-of-an-integer-variable-are-integers-it-takes
  ;; 2x in [1, 7]: x is 1, 2 or 3
  (ok (equal (kinded-canonical '(p ?x) '((:integer ?x) (>= (* 2 ?x) 1) (<= (* 2 ?x) 7)))
             '(((p ?x) (:integer ?x) (>= ?x 1) (<= ?x 3)) :fact)))
  (ok (equal (kinded-canonical '(p ?x) '((:integer ?x) (>= ?x 1.5) (<= ?x 3.5)))
             '(((p ?x) (:integer ?x) (>= ?x 2) (<= ?x 3)) :fact)))
  ;; a side with no bound has none
  (ok (equal (kinded-canonical '(p ?x) '((:integer ?x) (>= (* 2 ?x) 1))) '(((p ?x) (:integer ?x) (>= ?x 1)) :fact)))
  (ok (equal (kinded-canonical '(p ?x) '((:integer ?x) (<= (* 3 ?x) -1))) '(((p ?x) (:integer ?x) (<= ?x -1)) :fact)))
  (ok (equal (kinded-canonical '(p ?x) '((:integer ?x))) '(((p ?x) (:integer ?x)) :fact)))
  ;; the declarations come first, in the order of the pattern, whatever the order they were written in; a row
  ;; of several variables is the relaxation's
  (ok (equal (kinded-canonical '(p ?x ?y) '((>= ?y 0) (<= (+ (* 2 ?x) (* 2 ?y)) 5) (:integer ?y) (>= ?x 0) (:integer ?x)))
             '(((p ?x ?y) (:integer ?x) (:integer ?y) (>= ?x 0) (<= ?x 2) (>= ?y 0) (<= ?y 2)
                (<= (+ (* 2 ?x) (* 2 ?y)) 5))
               :fact)))
  ;; a bound of an integer variable is written also when the other rows imply it
  (ok (equal (kinded-canonical '(p ?b ?c) '((:boolean ?b) (:boolean ?c) (>= (+ ?b ?c) 1)))
             '(((p ?b ?c) (:integer ?b) (:integer ?c) (>= ?b 0) (<= ?b 1) (>= ?c 0) (<= ?c 1)
                (<= (+ (* -1 ?b) (* -1 ?c)) -1))
               :fact))))

(deftest an-integer-variable-with-one-value-is-that-number
  (ok (equal (kinded-canonical '(p ?x) '((:integer ?x) (>= ?x 1/2) (<= ?x 3/2))) '(((p 1)) :fact)))
  (ok (equal (kinded-canonical '(p ?x) '((:integer ?x) (>= (* 3 ?x) 4) (<= (* 3 ?x) 8))) '(((p 2)) :fact)))
  (ok (equal (kinded-canonical '(p ?x a) '((:boolean ?x) (>= ?x 1/3))) '(((p 1 a)) :fact)))
  ;; and what it fixes with it
  (ok (equal (kinded-canonical '(p ?x ?y) '((:integer ?x) (>= ?x 1/2) (<= ?x 3/2) (= ?y (* 1/2 ?x)))) '(((p 1 1/2)) :fact)))
  (ok (equal (kinded-canonical '(p ?x ?y) '((:integer ?x) (:integer ?y) (>= ?x 1) (<= (* 2 ?x) 3) (>= ?y ?x) (<= ?y (+ ?x 1/2))))
             '(((p 1 1)) :fact))))

(deftest a-set-with-points-and-no-integer-point-cannot-hold
  ;; each of these has a point with x = 1/2 or the like
  (dolist (constraints '(((:integer ?x) (>= (* 2 ?x) 1) (<= (* 2 ?x) 1))
                         ((:integer ?x) (>= (* 4 ?x) 5) (<= (* 4 ?x) 7))
                         ((:boolean ?x) (:boolean ?y) (= (+ ?x ?y) 1/2))
                         ((:integer ?x) (:integer ?y) (>= ?x 0) (<= ?x 3) (>= ?y 0) (<= ?y 3)
                          (= (- (* 2 ?x) (* 2 ?y)) 1))
                         ((:boolean ?x) (>= ?x 1/3) (<= ?x 2/3))))
    (ok (equal (kinded-canonical '(p ?x) constraints) '(nil :infeasible)))
    ;; the relaxation has a point
    (ok (store-satisfiable-p (exact-store) (relaxation constraints))))
  ;; such a fact is no base fact, and no answer
  (ok (eq :infeasible-fact
          (syntax-reason (stand-in-program :facts '((:constrained (p ?x) (:integer ?x) (>= (* 2 ?x) 1) (<= (* 2 ?x) 1)))))))
  (let ((program (stand-in-program :facts '((:constrained (p ?x) (>= ?x 0) (<= ?x 9))))))
    (ok (null (query program '(p ?x) :where '((:integer ?x) (>= (* 2 ?x) 3) (<= (* 2 ?x) 3)))))
    (ok (eq :infeasible-fact
            (syntax-reason (assert-fact program '(q ?x) :where '((:boolean ?x) (>= ?x 1/3) (<= ?x 2/3))))))))

(deftest a-boolean-is-written-as-an-integer-with-the-bounds-0-and-1
  (ok (equal (kinded-canonical '(p ?b) '((:boolean ?b))) '(((p ?b) (:integer ?b) (>= ?b 0) (<= ?b 1)) :fact)))
  ;; and it is nothing else: the same fact as the integer written out
  (ok (equal (kinded-canonical '(p ?b) '((:boolean ?b)))
             (kinded-canonical '(p ?b) '((:integer ?b) (>= ?b 0) (<= ?b 1)))))
  (ok (equal (kinded-canonical '(p ?b) '((:boolean ?b) (:integer ?b) (:boolean ?b) (<= ?b 7)))
             '(((p ?b) (:integer ?b) (>= ?b 0) (<= ?b 1)) :fact)))
  (ok (equal (kinded-canonical '(p ?b) '((:boolean ?b) (<= (* 2 ?b) 1))) '(((p 0)) :fact))))

(deftest integrality-passes-along-an-equality
  ;; y = x + 1 with x an integer: y is one too, and is written so
  (ok (equal (kinded-canonical '(p ?x ?y) '((:integer ?x) (>= (* 3 ?x) 2) (<= (* 3 ?x) 13) (= ?y (+ ?x 1))))
             '(((p ?x ?y) (:integer ?x) (:integer ?y) (>= ?x 1) (<= ?x 4) (>= ?y 2) (<= ?y 5)
                (= (+ (* 1 ?x) (* -1 ?y)) -1))
               :fact)))
  ;; an integer and a real variable that are always equal are one integer variable
  (ok (equal (kinded-canonical '(p ?x ?y) '((:integer ?y) (>= ?x 1/2) (<= ?x 7/2) (= ?x ?y)))
             '(((p ?x ?x) (:integer ?x) (>= ?x 1) (<= ?x 3)) :fact)))
  ;; a sum of integers is an integer: s needs no declaration, and a and b are eliminated
  (ok (equal (kinded-canonical '(p ?s) '((:integer ?a) (:integer ?b) (>= ?a 1) (<= ?a 4) (>= ?b 1) (<= ?b 4)
                                   (= ?s (+ ?a ?b))))
             '(((p ?s) (:integer ?s) (>= ?s 2) (<= ?s 8)) :fact)))
  ;; y = x + 1/2 is not an integer: y stays real, with the bounds it takes
  (ok (equal (kinded-canonical '(p ?x ?y) '((:integer ?x) (>= ?x 0) (<= ?x 3) (= (* 2 ?y) (+ (* 2 ?x) 1))))
             '(((p ?x ?y) (:integer ?x) (>= ?x 0) (<= ?x 3) (>= ?y 1/2) (<= ?y 7/2)
                (= (+ (* 1 ?x) (* -1 ?y)) -1/2))
               :fact))))

(deftest real-and-integer-variables-in-one-fact
  (let* ((constraints '((:boolean ?b) (>= ?x 0) (<= ?x (+ 1/2 ?b))))
         (f (canonical-fact '(p ?b ?x) constraints :store (exact-store))))
    ;; b is declared, x is not
    (ok (equal (remove-if-not (lambda (c) (member (first c) '(:integer :boolean))) (constrained-fact-constraints f))
               '((:integer ?b))))
    (ok (same-atoms-p f '(p ?b ?x) constraints (half-grid -1 2)))
    ;; x goes up to 3/2, at b = 1; the relaxation at b = 1/2 is no point of the fact
    (ok (equal (multiple-value-list (fact-bounds f '?x :store (exact-store))) '(0 3/2 :bounds)))
    (ok (equal (multiple-value-list (fact-bounds f '(+ ?x (* -1 ?b)) :store (exact-store))) '(-1 1/2 :bounds)))
    (ok (equal (multiple-value-list (fact-covers-p f (fact '(p 1 3/2)) :store (exact-store))) '(t t)))
    (ok (equal (multiple-value-list (fact-covers-p f (fact '(p 1/2 1/2)) :store (exact-store))) '(nil t)))
    (ok (equal (multiple-value-list (fact-covers-p f (fact '(p 0 1)) :store (exact-store))) '(nil t)))))

(deftest variables-outside-the-pattern-are-eliminated-exactly
  (flet ((agrees (pattern constraints values)
           (multiple-value-bind (f status) (canonical-fact pattern constraints :store (exact-store))
             (and (eq status :fact) (same-atoms-p f pattern constraints values)))))
    ;; an integer defined by an equality over integers is substituted: z = x - 2
    (ok (agrees '(p ?x ?y) '((:integer ?x) (:integer ?z) (>= ?z 1) (<= ?z 3) (= ?x (+ ?z 2)) (>= ?y ?z) (<= ?y 6))
                (half-grid 0 6)))
    (ok (equal (kinded-canonical '(p ?x) '((:integer ?x) (:integer ?z) (>= ?z 1) (<= ?z 3) (= ?x (+ ?z 2))))
               '(((p ?x) (:integer ?x) (>= ?x 3) (<= ?x 5)) :fact)))
    ;; the unit rule: y has the coefficient 1 or -1 in rows over integers only
    (ok (agrees '(p ?x ?z) '((:integer ?x) (:integer ?y) (:integer ?z) (>= ?x 0) (>= ?y ?x) (<= ?y 4) (>= ?z ?y)
                              (<= ?z (+ ?y 1)))
                (half-grid 0 5)))
    ;; a row is scaled first: 2t >= w and 2t <= 7 with w a constant here is t >= 2, t <= 3
    (ok (equal (kinded-canonical '(p ?s) '((:integer ?s) (:integer ?t) (>= (* 2 ?t) 3) (<= (* 2 ?t) 7) (>= ?s ?t) (<= ?s (+ ?t 1))))
               '(((p ?s) (:integer ?s) (>= ?s 2) (<= ?s 4)) :fact)))
    ;; a real variable is eliminated by projection, the integers left keep their points: 5 - 3/2 n >= 0
    (ok (equal (kinded-canonical '(p ?n) '((:integer ?n) (>= ?n 0) (= ?r (- 5 (* 3/2 ?n))) (>= ?r 0)))
               '(((p ?n) (:integer ?n) (>= ?n 0) (<= ?n 3)) :fact)))
    ;; an integer with one value is substituted, whatever its coefficients
    (ok (equal (kinded-canonical '(p ?x) '((:integer ?y) (>= (* 2 ?y) 1) (<= (* 2 ?y) 3) (= ?x (* 3/2 ?y)))) '(((p 3/2)) :fact)))
    (ok (agrees '(p ?x ?w) '((:integer ?y) (>= (* 2 ?y) 3) (<= (* 2 ?y) 5) (>= ?x (* 1/2 ?y)) (<= ?x ?w) (<= ?w 3))
                (half-grid 0 3)))))

(deftest-parametrize an-elimination-that-is-not-exact-is-refused
    ((pattern constraints)
     :rows '(;; x = 2y: the even numbers
             ((p ?x) ((:integer ?x) (:integer ?y) (>= ?y 0) (<= ?y 5) (= ?x (* 2 ?y))))
             ;; x = n/2: 0, 1/2, 1
             ((p ?x) ((:integer ?n) (>= ?n 0) (<= ?n 2) (= ?x (* 1/2 ?n))))
             ;; s in [a, a + 1/2] for an integer a: intervals with gaps
             ((p ?s) ((:integer ?a) (>= ?a 1) (<= ?a 4) (= ?s (+ ?a ?r)) (>= ?r 0) (<= ?r 1/2)))
             ;; the coefficients 3 and 2 on b: not the unit rule, and nothing is enumerated in this slice
             ((p ?s) ((:integer ?b) (:integer ?s) (>= ?b 0) (<= ?b 1) (>= ?s (* 3 ?b)) (<= ?s (+ 2 (* 2 ?b)))))))
  (multiple-value-bind (feature form)
      (unsupported-feature (canonical-fact pattern constraints :store (exact-store)))
    (ok (eq feature :integer-elimination))
    (ok (equal form constraints)))
  (multiple-value-bind (feature form)
      (unsupported-feature (store-project (exact-store) constraints (rest pattern)))
    (ok (eq feature :integer-elimination))
    (ok (equal form constraints)))
  ;; it is a CONSTRAINT-LOGIC-ERROR, and the store is still asked whether the set is empty first
  (ok (signals (canonical-fact pattern constraints :store (exact-store)) 'constraint-logic-error))
  (ok (equal (kinded-canonical pattern (append constraints '((<= ?b -1) (<= ?y -1) (<= ?n -1) (<= ?a 0))))
             '(nil :infeasible))))

(deftest two-forms-may-stand-for-the-same-integer-points
  ;; 2x + 2y <= 5 and x + y <= 2 have the same integer points; the rows written are the ones given
  (let ((loose (canonical-fact '(p ?x ?y) '((:integer ?x) (:integer ?y) (>= ?x 0) (>= ?y 0) (<= (+ (* 2 ?x) (* 2 ?y)) 5))
                               :store (exact-store)))
        (tight (canonical-fact '(p ?x ?y) '((:integer ?x) (:integer ?y) (>= ?x 0) (>= ?y 0) (<= (+ ?x ?y) 2))
                               :store (exact-store))))
    (ok (not (constrained-fact= loose tight)))
    (ok (equal (atoms-of (constrained-fact-pattern loose) (constrained-fact-constraints loose) (half-grid -1 3))
               (atoms-of (constrained-fact-pattern tight) (constrained-fact-constraints tight) (half-grid -1 3))))
    (ok (= 6 (length (atoms-of (constrained-fact-pattern tight) (constrained-fact-constraints tight) (half-grid -1 3)))))
    ;; each covers the other: covering is about the integer points, and the relaxation of one is not inside
    ;; the other's
    (ok (equal (multiple-value-list (fact-covers-p loose tight :store (exact-store))) '(t t)))
    (ok (equal (multiple-value-list (fact-covers-p tight loose :store (exact-store))) '(t t)))))

(deftest the-canonical-form-of-a-canonical-fact-is-itself
  (dolist (given '(((p ?x) ((:integer ?x) (>= (* 2 ?x) 1) (<= (* 2 ?x) 7)))
                   ((p ?b ?c) ((:boolean ?b) (:boolean ?c) (>= (+ ?b ?c) 1)))
                   ((p ?x ?y) ((:integer ?x) (>= ?x 0) (<= ?x 3) (= (* 2 ?y) (+ (* 2 ?x) 1))))
                   ((p ?b ?x) ((:boolean ?b) (>= ?x 0) (<= ?x (+ 1/2 ?b))))
                   ((p ?x ?y) ((:integer ?x) (:integer ?y) (>= ?x 0) (>= ?y 0) (<= (+ (* 2 ?x) (* 2 ?y)) 5)))))
    (let* ((f (canonical-fact (first given) (second given) :store (exact-store)))
           (again (canonical-fact (constrained-fact-pattern f) (constrained-fact-constraints f)
                                  :store (exact-store))))
      (ok (some (lambda (c) (eq (first c) :integer)) (constrained-fact-constraints f)))
      (ok (constrained-fact= f again))
      ;; and the form reads back
      (ok (equal (constrained-fact-form f) (cons :constrained (fact-form f))))
      (ok (constrained-fact= f (first (program-base-facts (stand-in-program :facts (list (constrained-fact-form f))))))))))

;;; D3.6 and D9: what the canonical form asks

(deftest a-fact-with-no-kind-asks-the-store-what-0-2-0-asks
  ;; the numbers are those of 0.2.0, measured before the slice
  (flet ((calls (thunk)
           (multiple-value-bind (values calls searches) (counted thunk)
             (declare (ignore values))
             (list calls searches))))
    (ok (equal (calls (lambda (store)
                        (canonical-fact '(p ?x ?y) '((>= ?x 1) (<= ?x ?z) (<= ?z 5) (>= ?y ?x) (<= ?y 7)) :store store)))
               '(1 0)))
    (ok (equal (calls (lambda (store)
                        (canonical-fact '(p ?x ?y) '((= ?x 3) (= ?y ?z) (= ?z (+ ?x 1))) :store store)))
               '(2 0)))
    (ok (equal (calls (lambda (store) (canonical-fact '(p ?x ?y) '((>= ?x 1) (<= ?x 0)) :store store))) '(1 0)))
    (ok (equal (calls (lambda (store)
                        (fact-covers-p (fact '(p ?x) '(>= ?x 0) '(<= ?x 9)) (fact '(p ?x) '(>= ?x 2) '(<= ?x 3))
                                       :store store)))
               '(1 0)))
    (ok (equal (calls (lambda (store)
                        (fact-bounds (fact '(p ?x ?y) '(>= ?x 1) '(<= ?x 4) '(= ?y (* 2 ?x))) '(+ ?x ?y) :store store)))
               '(1 0)))
    (ok (equal (calls (lambda (store)
                        (fact-sample (fact '(p ?x ?y) '(>= ?x 1) '(<= ?x 4) '(= ?y (* 2 ?x))) :store store)))
               '(1 0)))
    ;; and with a kind there is an integer search
    (ok (plusp (second (calls (lambda (store) (canonical-fact '(p ?x) '((:integer ?x) (>= ?x 1)) :store store))))))))

(deftest-parametrize the-canonical-form-costs-at-most-one-search-and-two-a-variable
    ((pattern constraints most)
     :rows '(((p ?x) ((:integer ?x) (>= (* 2 ?x) 1) (<= (* 2 ?x) 7)) 3)
             ((p ?x ?y) ((:integer ?x) (:integer ?y) (>= ?x 0) (>= ?y 0) (<= (+ (* 2 ?x) (* 2 ?y)) 5)) 5)
             ((p ?x ?y ?z) ((:integer ?x) (:integer ?y) (:boolean ?z) (>= ?x 0) (>= ?y ?z) (<= (+ ?x ?y) 4)) 7)
             ;; a variable that is eliminated costs no search
             ((p ?x) ((:integer ?x) (:integer ?z) (>= ?z 1) (<= ?z 3) (= ?x (+ ?z 2))) 3)
             ;; a set with no integer point is found empty by the first
             ((p ?x) ((:integer ?x) (>= (* 2 ?x) 1) (<= (* 2 ?x) 1)) 1)))
  (multiple-value-bind (values calls searches)
      (counted (lambda (store) (canonical-fact pattern constraints :store store)))
    (declare (ignore calls))
    (ok (member (second values) '(:fact :infeasible)))
    (ok (<= 1 searches most))))

(deftest the-canonical-form-under-a-budget
  ;; 2x - 2y = 1 over all integers: no search ends on its own, the budget stops it
  (ok (equal (kinded-canonical '(p ?x ?y) '((:integer ?x) (:integer ?y) (= (- (* 2 ?x) (* 2 ?y)) 1)) :budget 200)
             '(nil :budget)))
  ;; a search that is stopped without a point leaves the fact undecided
  (let ((store (make-store :backend (scripted-optimize-backend :budget))))
    (ok (equal (multiple-value-list (canonical-fact '(p ?x) '((:integer ?x) (>= ?x 1) (<= ?x 3)) :store store))
               '(nil :budget))))
  ;; a point from a stopped search shows the fact is not empty; a bound it did not prove is not written
  (let* ((backend (scripted-optimize-backend (stopped-with '((?x . 2)))
                                             (stopped-with '((?x . 2)) 1)))
         (store (make-store :backend backend)))
    (ok (equal (multiple-value-list (canonical-fact '(p ?x) '((:integer ?x) (>= ?x 1) (<= ?x 3)) :store store))
               '(nil :budget)))
    (ok (<= 2 (length (scripted-searches backend)) 3)))
  ;; with every search proven the fact is the fact
  (let ((store (make-store :backend (scripted-optimize-backend (stopped-with '((?x . 2)))))))
    (ok (equal (fact-form (canonical-fact '(p ?x) '((:integer ?x) (>= ?x 1) (<= ?x 3)) :store store))
               '((p ?x) (:integer ?x) (>= ?x 1) (<= ?x 3)))))
  ;; the budget of the call is the budget of each search
  (let* ((backend (scripted-optimize-backend))
         (store (make-store :backend backend :budget 777)))
    (setf *sink* (canonical-fact '(p ?x) '((:integer ?x) (>= ?x 1) (<= ?x 3)) :store store))
    (ok (equal (remove-duplicates (mapcar #'second (scripted-searches backend))) '(777)))
    (setf *sink* (canonical-fact '(p ?x) '((:integer ?x) (>= ?x 1) (<= ?x 3)) :store store :budget 55))
    (ok (equal (remove-duplicates (mapcar #'second (scripted-searches backend))) '(55 777)))))

;;; D5: covering

(deftest covering-is-about-the-integer-points
  (flet ((covers (general specific)
           (multiple-value-list (fact-covers-p general specific :store (exact-store)))))
    (let ((digits (fact '(p ?x) '(:integer ?x) '(>= ?x 0) '(<= ?x 9))))
      (ok (equal (covers digits (fact '(p ?x) '(:integer ?x) '(>= ?x 2) '(<= ?x 3))) '(t t)))
      (ok (equal (covers digits (fact '(p ?x) '(:integer ?x) '(>= ?x 2) '(<= ?x 13))) '(nil t)))
      (ok (equal (covers digits (fact '(p 4))) '(t t)))
      (ok (equal (covers digits (fact '(p 9/2))) '(nil t)))
      (ok (equal (covers digits (fact '(p a))) '(nil t)))
      ;; an integer fact does not cover a real one, a real fact covers the integer one inside it
      (ok (equal (covers digits (fact '(p ?x) '(>= ?x 2) '(<= ?x 3))) '(nil t)))
      (ok (equal (covers (fact '(p ?x) '(>= ?x 0) '(<= ?x 9)) (fact '(p ?x) '(:integer ?x) '(>= ?x 2) '(<= ?x 3)))
                 '(t t)))
      (ok (equal (covers (fact '(p ?x) '(>= ?x 5/2) '(<= ?x 9)) (fact '(p ?x) '(:integer ?x) '(>= ?x 2) '(<= ?x 3)))
                 '(nil t)))
      ;; the integers of [5/2, 7/2] are inside 3..3 though the interval is not
      (ok (equal (covers (fact '(p ?x) '(:integer ?x) '(>= ?x 3) '(<= ?x 3))
                         (fact '(p ?x) '(:integer ?x) '(>= (* 2 ?x) 5) '(<= (* 2 ?x) 7)))
                 '(t t)))
      ;; a variable that an equality makes an integer is one
      (ok (equal (covers (fact '(p ?x ?y) '(:integer ?x) '(:integer ?y))
                         (fact '(p ?x ?y) '(:integer ?x) '(>= ?x 0) '(<= ?x 3) '(= ?y (+ ?x 1))))
                 '(t t)))
      (ok (equal (covers (fact '(p ?x ?y) '(:integer ?x) '(:integer ?y))
                         (fact '(p ?x ?y) '(:integer ?x) '(>= ?x 0) '(<= ?x 3) '(= (* 2 ?y) ?x)))
                 '(nil t)))
      ;; the case that is not complete, stated in the contract: a real variable that takes integers only
      ;; for another reason is not accepted for an integer variable
      (ok (equal (covers digits (fact '(p ?x) '(>= ?x 2) '(<= ?x 2))) '(nil t)))
      ;; a Boolean in the general fact asks for 0 or 1
      (ok (equal (covers (fact '(p ?b) '(:boolean ?b)) (fact '(p ?b) '(:integer ?b) '(>= ?b 0) '(<= (* 2 ?b) 3))) '(t t)))
      (ok (equal (covers (fact '(p ?b) '(:boolean ?b)) (fact '(p ?b) '(:integer ?b) '(>= ?b 0) '(<= ?b 2))) '(nil t))))))

(deftest covering-with-kinds-asks-the-store-once
  ;; and a kind that the specific fact does not declare is seen without asking a backend
  (multiple-value-bind (values calls searches)
      (counted (lambda (store)
                 (fact-covers-p (fact '(p ?x) '(:integer ?x) '(>= ?x 0) '(<= ?x 9))
                                (fact '(p ?x) '(>= ?x 2) '(<= ?x 3))
                                :store store)))
    (ok (equal values '(nil t)))
    (ok (<= calls 1))
    (ok (zerop searches)))
  (multiple-value-bind (values calls)
      (counted (lambda (store)
                 (fact-covers-p (fact '(p ?x) '(:integer ?x) '(>= ?x 0) '(<= ?x 9))
                                (fact '(p ?x) '(:integer ?x) '(>= ?x 2) '(<= ?x 3))
                                :store store)))
    (ok (equal values '(t t)))
    (ok (= 1 calls)))
  ;; undecided when the store is
  (ok (equal (multiple-value-list
              (fact-covers-p (fact '(p ?x ?y) '(:integer ?x) '(:integer ?y) '(<= (+ ?x ?y) 2))
                             (fact '(p ?x ?y) '(:integer ?x) '(:integer ?y) '(<= (+ (* 2 ?x) (* 2 ?y)) 5))
                             :store (make-store :backend (scripted-optimize-backend :budget))))
             '(nil nil))))

;;; Programs on the stand-in backend: what the protocol alone decides

(defun kind-facts-program (&rest keys)
  (apply #'stand-in-program
         :facts '((:constrained (v ?x) (:integer ?x) (>= ?x 0) (<= ?x 5/2))
                  (:constrained (w ?x) (>= ?x 0) (<= ?x 5/2))
                  (:constrained (s ?b ?x) (:boolean ?b) (>= ?x 0) (<= ?x (+ 1/2 ?b)))
                  (n 0) (n 1/2) (n 2) (tag a))
         keys))

(deftest base-facts-with-kinds-are-kept-in-canonical-form
  (let ((program (kind-facts-program)))
    (ok (equal (fact-forms (program-facts program :relation 'v)) '(((v ?x) (:integer ?x) (>= ?x 0) (<= ?x 2)))))
    ;; equal base facts are one, whichever way they are written
    (assert-fact program '(v ?x) :where '((:integer ?x) (>= (* 3 ?x) -1) (<= (* 3 ?x) 7)))
    (ok (= 1 (length (program-facts program :relation 'v))))
    (ok (= 7 (length (program-base-facts program))))
    ;; the forms read back to the same facts
    (ok (equal (fact-forms (program-base-facts (stand-in-program
                                                :facts (mapcar #'constrained-fact-form (program-base-facts program)))))
               (fact-forms (program-base-facts program))))))

(deftest query-answers-carry-their-kinds
  (let ((program (kind-facts-program)))
    (flet ((answers (pattern &rest where) (fact-forms (query program pattern :where where))))
      (ok (equal (answers '(v ?x)) '(((v ?x) (:integer ?x) (>= ?x 0) (<= ?x 2)))))
      (ok (equal (answers '(v ?x) '(>= ?x 1/2)) '(((v ?x) (:integer ?x) (>= ?x 1) (<= ?x 2)))))
      (ok (equal (answers '(v ?x) '(>= ?x 3/2)) '(((v 2)))))
      ;; 5/2 is in the relaxation only
      (ok (null (answers '(v ?x) '(>= (* 2 ?x) 5))))
      ;; a kind in the query narrows the answer
      (ok (equal (answers '(w ?x) '(:integer ?x)) '(((w ?x) (:integer ?x) (>= ?x 0) (<= ?x 2)))))
      (ok (equal (answers '(w ?x) '(:boolean ?x)) '(((w ?x) (:integer ?x) (>= ?x 0) (<= ?x 1)))))
      (ok (equal (answers '(w ?x) '(:integer ?x) '(>= ?x 3/2)) '(((w 2)))))
      ;; on constants: an integer passes, another number and what is not a number do not
      (ok (equal (answers '(n ?x) '(:integer ?x)) '(((n 0)) ((n 2)))))
      (ok (equal (answers '(n ?x) '(:boolean ?x)) '(((n 0)))))
      (ok (null (answers '(tag ?x) '(:integer ?x))))
      (ok (equal (answers '(v 2)) '(((v 2)))))
      (ok (null (answers '(v 3/2))))
      (ok (equal (answers '(s 1 ?x)) '(((s 1 ?x) (>= ?x 0) (<= ?x 3/2)))))
      (ok (null (answers '(s 1/2 ?x)))))))

(deftest holds-p-wants-an-integer-at-an-integer-variables-place
  (let ((program (kind-facts-program)))
    (ok (equal (multiple-value-list (holds-p program '(v 2))) '(t t)))
    (ok (equal (multiple-value-list (holds-p program '(v 3/2))) '(nil t)))
    (ok (equal (multiple-value-list (holds-p program '(v 2.0))) '(t t)))
    (ok (equal (multiple-value-list (holds-p program '(v 3))) '(nil t)))
    (ok (equal (multiple-value-list (holds-p program '(v a))) '(nil t)))
    (ok (equal (multiple-value-list (holds-p program '(w 3/2))) '(t t)))
    (ok (equal (multiple-value-list (holds-p program '(s 1 5/4))) '(t t)))
    (ok (equal (multiple-value-list (holds-p program '(s 0 5/4))) '(nil t)))
    (ok (equal (multiple-value-list (holds-p program '(s 1/2 1/2))) '(nil t)))))

(deftest a-store-that-cannot-decide-an-integer-question
  ;; the :store signal of CL0, on a question with kinds: undecided is undecided, never a guess
  (let* ((store (make-counting-store))
         (program (kind-facts-program :store store)))
    (setf (counting-store-budget store) 0)
    (multiple-value-bind (values signals)
        (call-recording-budgets (lambda () (query program '(v ?x) :where '((>= ?x 1/2)))))
      (ok (equal signals '((:store 0))))
      (ok (equal values '(nil nil))))
    (multiple-value-bind (values signals)
        (call-recording-budgets (lambda () (query program '(v ?x) :where '((>= ?x 1/2)))) 100000)
      (ok (only-store-signals-p signals 0))
      (ok (equal (fact-forms (first values)) '(((v ?x) (:integer ?x) (>= ?x 1) (<= ?x 2)))))
      (ok (eq (second values) t)))
    ;; a base fact the store cannot decide stops the write
    (let ((c (undecided-condition (lambda () (assert-fact program '(z ?x) :where '((:integer ?x) (>= ?x 0)))))))
      (ok (typep c 'constraint-logic-undecided))
      (ok (equal (constraint-logic-undecided-form c) '(z ?x))))
    (ok (null (program-facts program :relation 'z)))))

(deftest the-delta-of-a-write-with-kinds
  (let ((program (kind-facts-program)))
    (assert-fact program '(k ?b ?x) :where '((:boolean ?b) (:integer ?x) (>= ?x ?b) (<= (* 2 ?x) 5)))
    (let ((delta (program-delta program)))
      (ok (equal (fact-forms (delta-added delta))
                 '(((k ?b ?x) (:integer ?b) (:integer ?x) (>= ?b 0) (<= ?b 1) (>= ?x 0) (<= ?x 2)
                    (<= (+ (* 1 ?b) (* -1 ?x)) 0)))))
      (ok (null (delta-removed delta)))
      ;; the plain form of a delta reads back
      (ok (equal (delta-form (make-delta :added (delta-added delta) :removed (delta-removed delta)))
                 (delta-form delta))))))
