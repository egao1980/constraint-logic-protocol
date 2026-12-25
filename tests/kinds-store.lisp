(in-package #:constraint-logic-protocol/tests)

;;; CL3: the store with kinds. Each question is exact or undecided over the integer points; a search that was
;;; stopped is a witness or nothing; the zero-one backend gets the 0-1 searches and changes no answer; STORE-OPTIMIZE
;;; and FACT-OPTIMUM hand out the solution of a search as it is. Scripted answers come from
;;; SCRIPTED-OPTIMIZE-BACKEND (kinds.lisp), counts from the counting backend of the conformance suite.

(defun bridge ()
  "A fresh SAT bridge, the zero-one backend of these tests."
  (make-instance 'optimize-protocol/sat:sat-bridge-backend))

(defun two-backends ()
  "A store with a counting exact backend and a counting zero-one backend; and the two backends."
  (let ((exact (make-counting-backend))
        (zero-one (make-counting-backend (bridge))))
    (values (make-store :backend exact :zero-one-backend zero-one) exact zero-one)))

(defun holds-at-p (constraints point)
  "Do CONSTRAINTS hold at POINT, an alist that gives every variable a number?"
  (every (lambda (c) (constraint-logic-protocol/conformance:constraint-true-p c point)) constraints))

(defparameter *parity* '((:integer ?x) (:integer ?y) (= (- (* 2 ?x) (* 2 ?y)) 1))
  "No integer point, a relaxation with points, and no bound on a variable: no search ends on its own.")

;;; The store itself

(deftest a-store-answers-kinds-and-is-a-linear-store
  (let ((store (exact-store)))
    (ok (typep store 'linear-store))
    (ok (null (store-zero-one-backend store)))
    (ok (equal (multiple-value-list (store-satisfiable-p store '((:integer ?x) (>= (* 2 ?x) 1) (<= (* 2 ?x) 3))))
               '(t t))))
  (let* ((zero-one (bridge))
         (store (make-store :backend (simplex) :zero-one-backend zero-one :budget 50)))
    (ok (typep store 'linear-store))
    (ok (eq (store-zero-one-backend store) zero-one))
    (ok (= 50 (store-budget store)))
    ;; a store that wraps another answers with the other's
    (ok (eq (store-zero-one-backend (make-counting-store :inner store)) zero-one))))

;;; STORE-SATISFIABLE-P

(deftest satisfiable-is-about-the-integer-points
  (let ((store (exact-store)))
    (flet ((ask (constraints &rest keys)
             (multiple-value-list (apply #'store-satisfiable-p store constraints keys))))
      (ok (equal (ask '((:integer ?x) (>= (* 2 ?x) 1) (<= (* 2 ?x) 3))) '(t t)))
      ;; x = 1/2 is the only point
      (ok (equal (ask '((:integer ?x) (>= (* 2 ?x) 1) (<= (* 2 ?x) 1))) '(nil t)))
      (ok (equal (ask (append *parity* '((>= ?x 0) (<= ?x 3) (>= ?y 0) (<= ?y 3)))) '(nil t)))
      (ok (equal (ask '((:boolean ?b) (:boolean ?c) (>= (+ ?b ?c) 3/2))) '(t t)))
      (ok (equal (ask '((:boolean ?b) (:boolean ?c) (= (+ ?b ?c) 1/2))) '(nil t)))
      ;; real and integer variables together
      (ok (equal (ask '((:integer ?n) (>= ?r 1/4) (<= ?r 1/2) (= ?n (* 3 ?r)))) '(t t)))
      (ok (equal (ask '((:integer ?n) (>= ?r 1/4) (<= ?r 1/2) (= ?n (* 2 ?r)))) '(t t)))
      (ok (equal (ask '((:integer ?n) (>= ?r 5/8) (<= ?r 7/8) (= ?n (* 4 ?r)))) '(t t)))
      (ok (equal (ask '((:integer ?n) (>= ?r 5/8) (<= ?r 7/8) (= ?n (* 2 ?r)))) '(nil t)))
      ;; a kind over a constant
      (ok (equal (ask '((:integer 3) (>= ?x 0))) '(t t)))
      (ok (equal (ask '((:boolean 2) (>= ?x 0))) '(nil t)))
      ;; no bound on the variables: the budget stops the search, and the answer is undecided
      (ok (equal (ask *parity* :budget 200) '(nil nil))))))

(deftest a-stopped-search-is-a-witness-or-nothing
  (let ((constraints '((:integer ?x) (>= (* 2 ?x) 1) (<= (* 2 ?x) 9))))
    (flet ((ask (&rest script)
             (multiple-value-list
              (store-satisfiable-p (make-store :backend (apply #'scripted-optimize-backend script)) constraints))))
      ;; a point found decides yes though the search was stopped
      (ok (equal (ask (stopped-with '((?x . 3)))) '(t t)))
      ;; stopped with no point and no proof: undecided
      (ok (equal (ask :budget) '(nil nil)))
      ;; proven empty
      (ok (equal (ask :infeasible) '(nil t)))
      (ok (equal (ask :pass) '(t t))))))

;;; STORE-ENTAILS-P

(deftest entailment-is-about-the-integer-points
  (let ((store (exact-store)))
    (flet ((ask (constraints constraint &rest keys)
             (multiple-value-list (apply #'store-entails-p store constraints constraint keys))))
      ;; true for the relaxation stays true, with the relaxation's evidence
      (destructuring-bind (entailed evidence decided) (ask '((:integer ?x) (>= ?x 1)) '(>= ?x 0))
        (ok (eq entailed t))
        (ok (eq (first evidence) :entailed))
        (ok (eq decided t)))
      ;; true over the integers only: 2x >= 1 gives x >= 1. A search proved it: no evidence.
      (ok (equal (ask '((:integer ?x) (>= (* 2 ?x) 1)) '(>= ?x 1)) '(t nil t)))
      (ok (equal (ask '((:integer ?x) (>= (* 2 ?x) 1) (<= (* 2 ?x) 9)) '(<= ?x 4)) '(t nil t)))
      (ok (equal (ask '((:integer ?x) (>= (* 2 ?x) 3) (<= (* 2 ?x) 5)) '(= ?x 2)) '(t nil t)))
      (ok (equal (ask '((:integer ?x) (:integer ?y) (>= ?x 0) (>= ?y 0) (<= (+ (* 2 ?x) (* 2 ?y)) 5)) '(<= (+ ?x ?y) 2))
                 '(t nil t)))
      ;; a set with no integer point entails everything
      (ok (equal (ask '((:integer ?x) (>= (* 2 ?x) 1) (<= (* 2 ?x) 1)) '(>= ?x 100)) '(t nil t)))
      ;; not entailed: the evidence is an integer point of the constraints where the constraint fails
      (loop for (constraints constraint) in '((((:integer ?x) (>= ?x 0)) (<= ?x 5))
                                              (((:integer ?x) (>= (* 2 ?x) 1) (<= (* 2 ?x) 9)) (<= ?x 3))
                                              (((:integer ?x) (>= (* 2 ?x) 3) (<= (* 2 ?x) 7)) (= ?x 2))
                                              (((:integer ?x) (>= (* 2 ?x) 1)) (<= ?x ?y))
                                              (((:boolean ?b) (>= ?x 0) (<= ?x (+ 1/2 ?b))) (<= ?x 1)))
            do (destructuring-bind (entailed evidence decided) (ask constraints constraint)
                 (ok (null entailed))
                 (ok (eq decided t))
                 (ok (eq (first evidence) :not-entailed))
                 (let ((point (getf (rest evidence) :values)))
                   (ok (holds-at-p constraints point))
                   (ok (not (holds-at-p (list constraint) point))))))
      ;; undecided under a budget
      (ok (equal (ask *parity* '(>= ?x 0) :budget 200) '(nil nil nil))))))

(deftest entailment-from-a-stopped-search
  ;; 2x in [1, 9]. The relaxation has x = 9/2, so it does not entail x <= 4 or x <= 3; the search is for the
  ;; largest violation, the left side minus the right side of a <=.
  (let ((constraints '((:integer ?x) (>= (* 2 ?x) 1) (<= (* 2 ?x) 9))))
    (flet ((ask (constraint &rest script)
             (let ((backend (apply #'scripted-optimize-backend script)))
               (values (multiple-value-list (store-entails-p (make-store :backend backend) constraints constraint))
                       backend))))
      ;; a point that violates decides no, though the search was stopped
      (ok (equal (ask '(<= ?x 3) (stopped-with '((?x . 4)) 3/2)) '(nil (:not-entailed :values ((?x . 4))) t)))
      ;; a proven bound that shows no violation decides yes
      (ok (equal (ask '(<= ?x 4) (stopped-with '((?x . 3)) 0)) '(t nil t)))
      (ok (equal (ask '(<= ?x 4) (lambda (problem) (op:make-solution problem :budget :bound 0))) '(t nil t)))
      ;; neither: undecided
      (ok (equal (ask '(<= ?x 4) (stopped-with '((?x . 3)) 1/2)) '(nil nil nil)))
      (ok (equal (ask '(<= ?x 4) (stopped-with '((?x . 3)))) '(nil nil nil)))
      (ok (equal (ask '(<= ?x 4) :budget) '(nil nil nil)))
      ;; what the search was for
      (multiple-value-bind (values backend) (ask '(<= ?x 4) :pass)
        (ok (equal values '(t nil t)))
        (ok (= 1 (length (scripted-searches backend))))
        (destructuring-bind (sense expression) (first (first (scripted-searches backend)))
          (ok (eq sense :maximize))
          (ok (holds-at-p (list (list '= expression 1)) '((?x . 5))))))
      ;; the relaxation is asked first: when it entails, there is no search
      (multiple-value-bind (values backend) (ask '(<= ?x 5))
        (ok (eq (first values) t))
        (ok (null (scripted-searches backend)))))))

;;; STORE-SUBSUMES-P

(deftest subsumption-with-kinds
  (let ((store (exact-store)))
    (flet ((ask (general specific &rest keys)
             (multiple-value-list (apply #'store-subsumes-p store general specific keys))))
      (ok (equal (ask '((:integer ?x) (>= ?x 0)) '((:integer ?x) (>= ?x 1) (<= ?x 3))) '(t t)))
      ;; a kind of GENERAL that SPECIFIC does not have: no
      (ok (equal (ask '((:integer ?x) (>= ?x 0)) '((>= ?x 1) (<= ?x 3))) '(nil t)))
      ;; the other way round it is covered
      (ok (equal (ask '((>= ?x 0)) '((:integer ?x) (>= ?x 1))) '(t t)))
      ;; over the integer points: 2x <= 7 is x <= 3
      (ok (equal (ask '((<= ?x 3)) '((:integer ?x) (<= (* 2 ?x) 7))) '(t t)))
      (ok (equal (ask '((<= ?x 3)) '((<= (* 2 ?x) 7))) '(nil t)))
      ;; a Boolean is an integer in 0..1
      (ok (equal (ask '((:boolean ?x)) '((:integer ?x) (>= ?x 0) (<= (* 2 ?x) 3))) '(t t)))
      (ok (equal (ask '((:boolean ?x)) '((:integer ?x) (>= ?x 0) (<= ?x 2))) '(nil t)))
      (ok (equal (ask '((:integer ?x)) '((:boolean ?x))) '(t t)))
      ;; a variable an equality makes an integer
      (ok (equal (ask '((:integer ?y)) '((:integer ?x) (= ?y (+ ?x 3)))) '(t t)))
      (ok (equal (ask '((:integer ?y)) '((:integer ?x) (= (* 2 ?y) ?x))) '(nil t)))
      ;; kinds over constants, as a covering by a pattern with a number makes them
      (ok (equal (ask '((:integer 3) (:boolean 1) (>= ?x 0)) '((>= ?x 1))) '(t t)))
      (ok (equal (ask '((:integer 5/2)) '((>= ?x 1))) '(nil t)))
      (ok (equal (ask '((:boolean 2)) '((>= ?x 1))) '(nil t)))
      ;; the stated case: a real variable with one value, an integer, is not accepted
      (ok (equal (ask '((:integer ?x)) '((>= ?x 2) (<= ?x 2))) '(nil t)))
      ;; undecided
      (ok (equal (ask '((>= ?x 0)) *parity* :budget 200) '(nil nil))))))

;;; STORE-BOUNDS

(deftest bounds-are-over-the-integer-points
  (let ((store (exact-store)))
    (flet ((ask (constraints expression &rest keys)
             (multiple-value-list (apply #'store-bounds store constraints expression keys))))
      (ok (equal (ask '((:integer ?x) (>= (* 2 ?x) 1) (<= (* 2 ?x) 7)) '?x) '(1 3 :bounds)))
      ;; x + y is at most 2 where the relaxation reaches 5/2
      (ok (equal (ask '((:integer ?x) (:integer ?y) (>= ?x 0) (>= ?y 0) (<= (+ (* 2 ?x) (* 2 ?y)) 5)) '(+ ?x ?y 1/2))
                 '(1/2 5/2 :bounds)))
      ;; a real expression of an integer: r = 5 - 3/2 n is 5, 7/2, 2 or 1/2, never 0
      (ok (equal (ask '((:integer ?n) (>= ?n 0) (= ?r (- 5 (* 3/2 ?n))) (>= ?r 0)) '?r) '(1/2 5 :bounds)))
      ;; no bound on a side: NIL, proven
      (ok (equal (ask '((:integer ?x) (>= (* 2 ?x) 1)) '?x) '(1 nil :bounds)))
      (ok (equal (ask '((:integer ?x)) '?x) '(nil nil :bounds)))
      ;; no integer point
      (ok (equal (ask '((:integer ?x) (>= (* 2 ?x) 1) (<= (* 2 ?x) 1)) '?x) '(nil nil :infeasible)))
      (ok (equal (ask '((:boolean 2) (>= ?x 0)) '?x) '(nil nil :infeasible)))
      (ok (equal (ask *parity* '?x :budget 200) '(nil nil :budget)))))
  ;; :bounds only when both sides are proven
  (let ((constraints '((:integer ?x) (>= (* 2 ?x) 1) (<= (* 2 ?x) 7))))
    (flet ((ask (&rest script)
             (multiple-value-list
              (store-bounds (make-store :backend (apply #'scripted-optimize-backend script)) constraints '?x))))
      (ok (equal (ask :pass :pass) '(1 3 :bounds)))
      (ok (equal (ask (stopped-with '((?x . 2)) 1) :pass) '(nil nil :budget)))
      (ok (equal (ask :pass (stopped-with '((?x . 2)) 3)) '(nil nil :budget)))
      (ok (equal (ask :budget :pass) '(nil nil :budget))))))

;;; STORE-SAMPLE

(deftest a-sample-is-an-integer-point
  (let ((store (exact-store)))
    ;; one point only
    (ok (equal (multiple-value-list
                (store-sample store '((:integer ?x) (>= (* 2 ?x) 3) (<= (* 2 ?x) 5) (= ?y (+ ?x 1/2)))))
               '(((?x . 2) (?y . 5/2)) :sample)))
    (let ((constraints '((:integer ?x) (:boolean ?b) (>= ?x (+ 1/2 ?b)) (<= ?x 9/2) (>= ?r ?x) (<= ?r (+ ?x 1/3)))))
      (multiple-value-bind (point status) (store-sample store constraints)
        (ok (eq status :sample))
        (ok (equal (mapcar #'car point) '(?x ?b ?r)))
        (ok (holds-at-p constraints point))))
    (ok (equal (multiple-value-list (store-sample store '((:integer ?x) (>= (* 2 ?x) 1) (<= (* 2 ?x) 1))))
               '(nil :infeasible)))
    (ok (equal (multiple-value-list (store-sample store *parity* :budget 200)) '(nil :budget))))
  ;; the point of a stopped search is a sample
  (ok (equal (multiple-value-list
              (store-sample (make-store :backend (scripted-optimize-backend (stopped-with '((?x . 3)))))
                            '((:integer ?x) (>= ?x 1) (<= ?x 4))))
             '(((?x . 3)) :sample)))
  ;; FACT-SAMPLE of a fact with kinds is one of its atoms
  (multiple-value-bind (atom status)
      (fact-sample (fact '(p ?x ?y) '(:integer ?x) '(>= (* 2 ?x) 3) '(<= (* 2 ?x) 5) '(= ?y (+ ?x 1/2)))
                   :store (exact-store))
    (ok (equal atom '(p 2 5/2)))
    (ok (eq status :sample))))

;;; STORE-CORE

(deftest a-core-is-irreducible-over-the-integer-points
  (let ((store (exact-store)))
    (flet ((ask (constraints &rest keys) (multiple-value-list (apply #'store-core store constraints keys))))
      ;; the two rows hold together at x = 1/2: they are a core because x is an integer. The declaration is
      ;; no member, and the positions are those of the list as given.
      (ok (equal (ask '((:integer ?x) (>= (* 2 ?x) 1) (<= (* 2 ?x) 1) (>= ?x -5))) '((1 2) t)))
      (ok (equal (ask '((>= ?x -5) (>= (* 2 ?x) 1) (:integer ?x) (<= (* 2 ?x) 1))) '((1 3) t)))
      (ok (equal (ask '((>= ?y 0) (:boolean ?b) (>= ?b 2))) '((2) t)))
      (ok (equal (ask '((:integer ?a) (>= ?a 1) (<= ?a 4) (= (* 2 ?a) 5))) '((3) t)))
      ;; a set with an integer point has none
      (ok (equal (ask '((:integer ?x) (>= ?x 0) (<= ?x 3))) '(nil nil)))
      ;; a kind over a constant that does not hold: nothing else is needed
      (ok (equal (ask '((:integer 1/2) (>= ?x 0))) '(nil t)))
      ;; a core of the relaxation is one
      (ok (equal (ask '((:integer ?x) (>= ?x 3) (<= ?x 9) (<= ?x 2))) '((1 3) t))))))

(deftest a-core-returns-under-the-budget
  ;; x + y = 1/2 over two Booleans written as rows. Without the bounds of a variable the rest has no integer
  ;; point and no search for one ends: the store's budget stops each search, and a row that could not be shown
  ;; needless stays. (optimize-protocol's INFEASIBLE-CORE has no :BUDGET of its own.)
  (let ((constraints '((:integer ?x) (:integer ?y) (>= ?x 0) (<= ?x 1) (>= ?y 0) (<= ?y 1) (= (+ ?x ?y) 1/2))))
    (multiple-value-bind (core infeasible-p) (store-core (exact-store 300) constraints)
      (ok (eq infeasible-p t))
      (ok (member 6 core))
      (ok (equal core (sort (copy-list core) #'<)))
      (ok (subsetp core '(2 3 4 5 6)))
      ;; the rows of the core cannot hold together over the integers
      (ok (null (atoms-of '(p ?x ?y)
                          (append '((:integer ?x) (:integer ?y)) (mapcar (lambda (i) (nth i constraints)) core))
                          (half-grid -3 3)))))
    ;; with no budget at all nothing is shown
    (ok (equal (multiple-value-list (store-core (exact-store) constraints :budget 0)) '(nil nil)))))

;;; STORE-PROJECT

(deftest projection-keeps-the-integer-points
  (let ((store (exact-store)))
    (flet ((agrees (constraints variables values)
             (multiple-value-bind (projected status) (store-project store constraints variables)
               (and (eq status :projected)
                    (let ((mine (atoms-of (cons 'p variables) projected values))
                          (theirs (atoms-of (cons 'p variables) constraints values)))
                      (and theirs (subsetp mine theirs :test #'equal) (subsetp theirs mine :test #'equal)))))))
      (ok (agrees '((:integer ?x) (:integer ?y) (>= ?y 0) (<= ?y 5) (= ?x (+ ?y 2))) '(?x) (half-grid 0 8)))
      (ok (agrees '((:boolean ?b) (:integer ?n) (>= ?r ?n) (<= ?r 7/2) (>= ?n ?b)) '(?b ?n) (half-grid -1 4)))
      (ok (agrees '((:integer ?x) (:integer ?y) (:integer ?z) (>= ?x 0) (>= ?z ?y) (<= ?z (+ ?y 1)) (>= ?y ?x) (<= ?y 4))
                  '(?x ?z) (half-grid 0 5)))
      (ok (agrees '((:integer ?x) (:integer ?y) (>= (* 2 ?y) 1) (<= (* 2 ?y) 3) (= ?x (* 2 ?y))) '(?x) (half-grid 0 4))))
    ;; the declarations of the variables kept come first, in their order; a Boolean is an integer
    (multiple-value-bind (projected status)
        (store-project store '((:boolean ?b) (:integer ?n) (>= ?r ?n) (<= ?r 7/2) (>= ?n ?b)) '(?b ?n))
      (ok (eq status :projected))
      (ok (equal (subseq projected 0 2) '((:integer ?b) (:integer ?n))))
      (ok (notany (lambda (c) (member (first c) '(:integer :boolean))) (subseq projected 2))))
    ;; a variable an equality makes an integer is declared
    (ok (equal (first (store-project store '((:integer ?y) (>= ?y 0) (<= ?y 5) (= ?x (+ ?y 2))) '(?x))) '(:integer ?x)))
    ;; what cannot hold
    (ok (equal (multiple-value-list (store-project store '((:integer 1/2) (>= ?x 0)) '(?x)))
               '(((<= 0 -1)) :infeasible)))
    (ok (equal (multiple-value-list (store-project store '((:integer ?x) (>= ?x 3) (<= ?x 2)) '(?x)))
               '(((<= 0 -1)) :infeasible)))))

;;; STORE-OPTIMIZE and FACT-OPTIMUM

(defun solution-facts (solution)
  "What acceptance criteria read of SOLUTION: its status, objective, bound and gap."
  (list (op:solution-status solution)
        (and (member (op:solution-status solution) '(:optimal :feasible)) (op:solution-objective solution))
        (op:solution-bound solution)
        (op:solution-gap solution)))

(defun logic-point (values)
  "VALUES of a solution of STORE-OPTIMIZE, whose variables are named without the question mark, as a point of
the constraints: x is ?x again."
  (loop for (name . value) in values
        collect (cons (intern (format nil "?~a" (symbol-name name)) (symbol-package name)) value)))

(defparameter *knapsack*
  '((:integer ?x) (:integer ?y) (>= ?x 0) (>= ?y 0) (<= (+ (* 2 ?x) (* 2 ?y)) 5)))

(deftest store-optimize-answers-the-solution-of-the-search
  (let ((store (exact-store)))
    ;; proven: 2, where the relaxation reaches 5/2
    (let ((solution (store-optimize store *knapsack* :maximize '(+ ?x ?y))))
      (ok (equal (solution-facts solution) '(:optimal 2 2 0)))
      (ok (holds-at-p *knapsack* (logic-point (op:solution-values solution))))
      ;; the variables of the solution are no logic variables: ?x is x, of the same package, in the order of
      ;; their first occurrence in the constraints and the expression
      (ok (equal (mapcar #'car (op:solution-values solution)) '(x y)))
      (ok (= 2 (+ (op:solution-value solution 'x) (op:solution-value solution 'y)))))
    (ok (equal (solution-facts (store-optimize store *knapsack* :minimize '(+ ?x (* 2 ?y) 1))) '(:optimal 1 1 0)))
    ;; without kinds it is the linear program
    (ok (equal (solution-facts (store-optimize store (relaxation *knapsack*) :maximize '(+ ?x ?y))) '(:optimal 5/2 5/2 0)))
    (ok (eq :infeasible (op:solution-status (store-optimize store '((:integer ?x) (>= (* 2 ?x) 1) (<= (* 2 ?x) 1))
                                                            :maximize '?x))))
    (ok (eq :infeasible (op:solution-status (store-optimize store '((:integer 1/2) (>= ?x 0)) :maximize '?x))))
    (ok (eq :unbounded (op:solution-status (store-optimize store '((:integer ?x) (>= ?x 0)) :maximize '?x))))
    (ok (eq :budget (op:solution-status (store-optimize store *parity* :maximize '?x :budget 200))))
    (ok (signals (store-optimize store *knapsack* :sideways '?x) 'type-error))))

(deftest a-search-stopped-early-is-feasible-with-its-bound-and-gap
  ;; the search was stopped with the point (3 1) and the proof that nothing is above 5
  (let* ((backend (scripted-optimize-backend (stopped-with '((x . 3) (y . 1)) 5)))
         (store (make-store :backend backend :budget 40))
         (constraints '((:integer ?x) (:integer ?y) (>= ?x 0) (>= ?y 0) (<= (+ ?x ?y) 9/2)))
         (solution (store-optimize store constraints :maximize '(+ ?x ?y))))
    ;; the solution is the backend's, untouched: no tolerance, no rounding to :optimal
    (ok (eq solution (scripted-last-solution backend)))
    (ok (equal (solution-facts solution) '(:feasible 4 5 1)))
    (ok (equal (op:solution-values solution) '((x . 3) (y . 1))))
    (ok (equal (first (scripted-searches backend)) '((:maximize (+ x y)) 40)))
    ;; and FACT-BOUNDS, which is exact, does not take it for a bound
    (let ((store (make-store :backend (scripted-optimize-backend :pass (stopped-with '((?x . 3) (?y . 1)) 5)))))
      (ok (equal (multiple-value-list
                  (fact-bounds (make-constrained-fact '(p ?x ?y) constraints) '(+ ?x ?y) :store store))
                 '(nil nil :budget))))))

(deftest a-proven-solution-is-left-alone
  (let* ((backend (scripted-optimize-backend))
         (store (make-store :backend backend))
         (solution (store-optimize store *knapsack* :maximize '(+ ?x ?y))))
    (ok (eq solution (scripted-last-solution backend)))
    (ok (equal (solution-facts solution) '(:optimal 2 2 0)))
    (ok (= 1 (length (scripted-searches backend))))))

;;; Acceptance: whether an answer is good enough is judged by criteria, never by a tolerance of the store

(defun accepted-p (solution &rest keys)
  "Does optimize-protocol/acceptance accept SOLUTION? KEYS are those of its JUDGE."
  (optimize-protocol/acceptance:judgement-accepted-p (apply #'optimize-protocol/acceptance:judge solution keys)))

(defparameter *nine-halves* '((:integer ?x) (:integer ?y) (>= ?x 0) (>= ?y 0) (<= (+ ?x ?y) 9/2))
  "x + y is at most 4 over the integers.")

(defun stopped-optimum (values &optional bound)
  "STORE-OPTIMIZE of x + y over *NINE-HALVES* on a search that was stopped with VALUES and the proven BOUND."
  (store-optimize (make-store :backend (scripted-optimize-backend (stopped-with values bound)))
                  *nine-halves* :maximize '(+ ?x ?y)))

(deftest acceptance-criteria-judge-a-search-stopped-early
  ;; stopped at (3 1), worth 4, with the proof that nothing is above 5: the gap is 1
  (let ((solution (stopped-optimum '((x . 3) (y . 1)) 5))
        (bounded optimize-protocol/acceptance:*bounded-criteria*))
    (ok (equal (solution-facts solution) '(:feasible 4 5 1)))
    ;; the default criteria: there is an answer and nothing contradicts the problem
    (ok (accepted-p solution))
    ;; it was measured against a proven bound
    (ok (accepted-p solution :criteria bounded))
    ;; a purpose says how far from proven is good enough, as a fact
    (ok (accepted-p solution :criteria bounded :facts '((:at-most :gap 0 2))))
    (ok (accepted-p solution :criteria bounded :facts '((:at-most :gap 0 1))))
    (ok (not (accepted-p solution :criteria bounded :facts '((:at-most :gap 0 1/2)))))
    (ok (not (accepted-p solution :facts '((:at-most :gap 0 1/2)))))
    ;; a purpose that wants the proof
    (ok (not (accepted-p solution :criteria (optimize-protocol/acceptance:make-criteria :goal '(:status :optimal))))))
  ;; stopped with a point and no bound: an answer, not one measured against a bound
  (let ((solution (stopped-optimum '((x . 3) (y . 1)))))
    (ok (eq :feasible (op:solution-status solution)))
    (ok (accepted-p solution))
    (ok (not (accepted-p solution :criteria optimize-protocol/acceptance:*bounded-criteria*))))
  ;; the store hands on what the backend said: a point that is none of the problem is refused by the criteria
  (ok (not (accepted-p (stopped-optimum '((x . 4) (y . 1)) 5)))))

(deftest acceptance-criteria-accept-a-proven-optimum
  (let ((solution (store-optimize (exact-store) *nine-halves* :maximize '(+ ?x ?y)))
        (bounded optimize-protocol/acceptance:*bounded-criteria*))
    (ok (equal (solution-facts solution) '(:optimal 4 4 0)))
    (ok (accepted-p solution))
    (ok (accepted-p solution :criteria bounded))
    ;; the strict purposes that refuse the stopped search
    (ok (accepted-p solution :criteria bounded :facts '((:at-most :gap 0 1/2))))
    (ok (accepted-p solution :criteria bounded :facts '((:at-most :gap 0 0))))
    (ok (accepted-p solution :criteria (optimize-protocol/acceptance:make-criteria :goal '(:status :optimal))))))

(deftest the-optimum-over-a-fact-is-judged-the-same-way
  (let* ((f (make-constrained-fact '(p ?x ?y) *nine-halves*))
         (bounded optimize-protocol/acceptance:*bounded-criteria*)
         (stopped (fact-optimum f :maximize '(+ ?x ?y)
                                  :store (make-store :backend (scripted-optimize-backend
                                                               (stopped-with '((x . 2) (y . 2)) 9/2)))))
         (proven (fact-optimum f :maximize '(+ ?x ?y) :store (exact-store))))
    (ok (equal (solution-facts stopped) '(:feasible 4 9/2 1/2)))
    (ok (accepted-p stopped :criteria bounded :facts '((:at-most :gap 0 1/2))))
    (ok (not (accepted-p stopped :criteria bounded :facts '((:at-most :gap 0 1/4)))))
    (ok (accepted-p proven :criteria bounded :facts '((:at-most :gap 0 1/4))))
    ;; a solution over a Boolean fact, from the zero-one backend
    (let ((choice (fact-optimum (make-constrained-fact '(q ?a ?b) '((:boolean ?a) (:boolean ?b) (<= (+ ?a ?b) 1)))
                                :maximize '(+ ?a (* 2 ?b))
                                :store (make-store :backend (simplex) :zero-one-backend (bridge)))))
      (ok (equal (solution-facts choice) '(:optimal 2 2 0)))
      (ok (equal (op:solution-value choice 'b) 1))
      (ok (accepted-p choice :criteria bounded :facts '((:at-most :gap 0 0)))))))

(deftest fact-optimum-is-the-optimum-over-a-fact
  (let ((f (make-constrained-fact '(p ?x ?y) *knapsack*))
        (store (exact-store)))
    (ok (equal (solution-facts (fact-optimum f :maximize '(+ ?x (* 2 ?y)) :store store)) '(:optimal 4 4 0)))
    (ok (equal (op:solution-values (fact-optimum f :maximize '(+ ?x (* 2 ?y)) :store store)) '((x . 0) (y . 2))))
    (ok (equal (solution-facts (fact-optimum f :minimize '?x :store store)) '(:optimal 0 0 0)))
    ;; a fact whose constraints are over what is not a number has no point
    (ok (eq :infeasible (op:solution-status (fact-optimum (fact '(p ?x) '(:integer ?x) '(>= ?x wide)) :maximize '?x
                                                          :store store))))
    ;; the expression and the fact are checked as FACT-BOUNDS checks them
    (ok (refused :non-linear '(* ?x ?y) (fact-optimum f :maximize '(* ?x ?y) :store store)))
    (ok (refused :non-linear '(+ ?x ?z) (fact-optimum f :maximize '(+ ?x ?z) :store store)))
    (ok (refused :malformed '((:integer ?x ?y))
          (fact-optimum (fact '(p ?x ?y) '(:integer ?x ?y)) :maximize '?x :store store)))
    (ok (signals (fact-optimum f :most '?x :store store) 'type-error))
    ;; the budget and the store are handed on
    (let* ((backend (scripted-optimize-backend (stopped-with '((x . 1) (y . 1)) 5/2)))
           (solution (fact-optimum f :maximize '(+ ?x ?y) :store (make-store :backend backend) :budget 9)))
      (ok (eq solution (scripted-last-solution backend)))
      (ok (equal (solution-facts solution) '(:feasible 2 5/2 1/2)))
      (ok (equal (second (first (scripted-searches backend))) 9)))
    ;; the default store
    (let ((*constraint-store* (exact-store)))
      (ok (equal (solution-facts (fact-optimum f :maximize '?y)) '(:optimal 2 2 0))))))

;;; The zero-one backend

(deftest-parametrize a-zero-one-question-goes-to-the-zero-one-backend
    ((constraints zero-one-p)
     :rows '((((:boolean ?b) (:boolean ?c) (>= (+ ?b ?c) 1)) t)
             ;; an integer whose own rows keep it in 0..1 is one
             (((:integer ?b) (>= ?b 0) (<= ?b 1) (:boolean ?c) (<= (+ ?b ?c) 1)) t)
             (((:integer ?b) (>= (* 2 ?b) 1) (<= (* 3 ?b) 3)) t)
             ;; not 0-1: a wider integer, a real variable, a bound that only follows from other rows
             (((:integer ?b) (>= ?b 0) (<= ?b 2) (:boolean ?c) (<= (+ ?b ?c) 1)) nil)
             (((:boolean ?b) (>= ?x 0) (<= ?x ?b)) nil)
             (((:boolean ?c) (:integer ?b) (>= ?b 0) (<= ?b ?c)) nil)))
  (multiple-value-bind (store exact zero-one) (two-backends)
    (ok (equal (multiple-value-list (store-satisfiable-p store constraints)) '(t t)))
    (ok (= 1 (+ (counting-backend-integer-searches exact) (counting-backend-integer-searches zero-one))))
    (ok (= (if zero-one-p 1 0) (counting-backend-integer-searches zero-one)))
    ;; nothing but integer searches goes to the zero-one backend
    (ok (zerop (counting-backend-other-questions zero-one)))))

(deftest the-relaxation-and-plain-questions-go-to-the-exact-backend
  (multiple-value-bind (store exact zero-one) (two-backends)
    ;; a question with no kind
    (ok (equal (multiple-value-list (store-satisfiable-p store '((>= ?x 0) (<= ?x 1)))) '(t t)))
    (ok (equal (multiple-value-list (store-bounds store '((>= ?x 0) (<= ?x 1)) '?x)) '(0 1 :bounds)))
    (ok (zerop (+ (counting-backend-integer-searches zero-one) (counting-backend-other-questions zero-one))))
    (ok (zerop (counting-backend-integer-searches exact)))
    (ok (plusp (counting-backend-other-questions exact)))
    ;; entailment over Booleans: the relaxation first, on the exact backend; then the search, on the zero-one
    (ok (equal (multiple-value-list
                (store-entails-p store '((:boolean ?b) (:boolean ?c) (>= (+ (* 2 ?b) (* 2 ?c)) 1)) '(>= (+ ?b ?c) 1)))
               '(t nil t)))
    (ok (zerop (counting-backend-integer-searches exact)))
    (ok (= 1 (counting-backend-integer-searches zero-one)))
    ;; a core is asked of the exact backend
    (ok (equal (multiple-value-list (store-core store '((:boolean ?b) (>= (* 2 ?b) 1) (<= (* 2 ?b) 1)))) '((1 2) t)))
    (ok (= 1 (counting-backend-integer-searches zero-one)))))

(deftest the-zero-one-backend-is-the-one-that-answers
  ;; a zero-one backend that says no to everything: the 0-1 question is its, the other question is not
  (let ((store (make-store :backend (simplex) :zero-one-backend (scripted-optimize-backend :infeasible :infeasible))))
    (ok (equal (multiple-value-list (store-satisfiable-p store '((:boolean ?b) (:boolean ?c) (>= (+ ?b ?c) 1))))
               '(nil t)))
    (ok (equal (multiple-value-list (store-satisfiable-p store '((:boolean ?b) (:integer ?n) (>= ?n ?b) (<= ?n 2))))
               '(t t)))
    (ok (= 1 (length (scripted-script (store-zero-one-backend store)))))))

(deftest-parametrize the-answers-do-not-depend-on-the-zero-one-backend
    ((constraints)
     :rows '((((:boolean ?a) (:boolean ?b) (:boolean ?c) (>= (+ ?a ?b ?c) 2) (<= (+ ?a ?b) 1)))
             (((:boolean ?a) (:boolean ?b) (:boolean ?c) (= (+ ?a ?b ?c) 3/2)))
             (((:boolean ?a) (:boolean ?b) (:boolean ?c) (>= (+ (* 2 ?a) (* 2 ?b) (* 2 ?c)) 3) (<= (+ ?a ?c) 1)))
             (((:integer ?a) (>= ?a 0) (<= ?a 1) (:boolean ?b) (:boolean ?c) (>= ?a ?b) (>= ?b ?c)))))
  (let ((plain (exact-store))
        (routed (make-store :backend (simplex) :zero-one-backend (bridge))))
    (flet ((same (question)
             (equal (multiple-value-list (funcall question plain)) (multiple-value-list (funcall question routed)))))
      (ok (same (lambda (store) (store-satisfiable-p store constraints))))
      (ok (same (lambda (store) (store-bounds store constraints '(+ ?a (* 2 ?b) (* 3 ?c))))))
      (ok (same (lambda (store) (store-bounds store constraints '?c))))
      (ok (same (lambda (store) (store-subsumes-p store '((:boolean ?a) (>= (+ ?a ?c) 1)) constraints))))
      (ok (same (lambda (store) (store-core store constraints))))
      (ok (same (lambda (store)
                  (multiple-value-bind (f status) (canonical-fact '(p ?a ?b ?c) constraints :store store)
                    (values (fact-form f) status)))))
      (ok (same (lambda (store)
                  (multiple-value-bind (f status) (canonical-fact '(p ?a ?c) constraints :store store)
                    (values (fact-form f) status)))))
      (ok (same (lambda (store)
                  (multiple-value-bind (entailed evidence decided) (store-entails-p store constraints '(<= (+ ?b ?c) 1))
                    (declare (ignore evidence))
                    (values entailed decided)))))
      (ok (same (lambda (store) (solution-facts (store-optimize store constraints :maximize '(+ ?a (* 2 ?b) (* 3 ?c))))))))))

(deftest a-zero-one-optimum-on-the-zero-one-backend
  ;; seven items, weights and profits; the best load of weight 11 is worth 27
  (let* ((items '((?a 12 5) (?b 10 4) (?c 9 4) (?d 7 3) (?e 6 3) (?f 5 2) (?g 4 2)))
         (constraints (append (loop for (v) in items collect (list :boolean v))
                              (list (list '<= (cons '+ (loop for (v nil w) in items collect (list '* w v))) 11))))
         (profit (cons '+ (loop for (v p) in items collect (list '* p v)))))
    (multiple-value-bind (store exact zero-one) (two-backends)
      (let ((solution (store-optimize store constraints :maximize profit)))
        (ok (equal (solution-facts solution) '(:optimal 27 27 0)))
        (ok (holds-at-p constraints (logic-point (op:solution-values solution))))
        (ok (zerop (counting-backend-integer-searches exact)))
        (ok (= 1 (counting-backend-integer-searches zero-one)))))
    (ok (equal (solution-facts (store-optimize (exact-store) constraints :maximize profit)) '(:optimal 27 27 0)))))
