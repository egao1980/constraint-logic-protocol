(in-package #:constraint-logic-protocol/conformance)

;;; The step budget, the store's budget during evaluation, and the store a ground program never asks.

(defparameter *counting-rule*
  '(rule (n ?y) :- (n ?x) (:where (= ?y (+ ?x 1)))))

(defun counted-up-to (k)
  "The patterns (n 0) ... (n K)."
  (loop for i from 0 to k collect (list 'n i)))

(deftest-parametrize counting-stops-at-its-budget
    ((budget)
     :rows '((0) (1) (5) (12)))
  ;; (n 0) is a base fact; each step derives the next number, and nothing ends it
  (multiple-value-bind (program signals)
      (with-budget-handler () (program :rules (list *counting-rule*) :facts '((n 0)) :budget budget))
    (ok (equal signals (list (list :steps budget))))
    (ok (equal (patterns program) (counted-up-to budget)))
    (ok (null (program-complete-p program)))
    (ok (eql (program-steps program) budget))
    (ok (equal (multiple-value-list (program-termination program)) '(:budget (n))))
    ;; an incomplete program answers from what was derived
    (ok (eq t (holds-p program (list 'n budget))))
    (ok (null (holds-p program (list 'n (1+ budget)))))
    (multiple-value-bind (answers complete-p) (query program '(n ?x))
      (ok (= (length answers) (1+ budget)))
      (ok (null complete-p)))))

(deftest counting-goes-on-with-store-value
  (multiple-value-bind (program signals)
      (with-budget-handler (3) (program :rules (list *counting-rule*) :facts '((n 0)) :budget 5))
    ;; the second signal was declined
    (ok (= 2 (length signals)))
    (ok (equal (first signals) '(:steps 5)))
    (ok (eq (first (second signals)) :steps))
    (ok (equal (patterns program) (counted-up-to 8)))
    (ok (null (program-complete-p program)))
    (ok (eql (program-steps program) 8)))
  (multiple-value-bind (program signals)
      (with-budget-handler (1 1 10) (program :rules (list *counting-rule*) :facts '((n 0)) :budget 0))
    (ok (= 4 (length signals)))
    (ok (equal (patterns program) (counted-up-to 12)))
    (ok (eql (program-steps program) 12))))

(defparameter *bounded-counting-rule*
  '(rule (n ?y) :- (n ?x) (:where (= ?y (+ ?x 1)) (<= ?y 10))))

(deftest counting-that-ends-within-its-budget-is-complete
  ;; ten steps are needed and ten are allowed: nothing is signalled
  (multiple-value-bind (program signals)
      (with-budget-handler () (program :rules (list *bounded-counting-rule*) :facts '((n 0)) :budget 10))
    (ok (null signals))
    (ok (equal (patterns program) (counted-up-to 10)))
    (ok (eq (program-complete-p program) t))
    (ok (eql (program-steps program) 10))
    (ok (eq t (nth-value 1 (query program '(n ?x))))))
  ;; one step short
  (multiple-value-bind (program signals)
      (with-budget-handler () (program :rules (list *bounded-counting-rule*) :facts '((n 0)) :budget 9))
    (ok (equal signals '((:steps 9))))
    (ok (equal (patterns program) (counted-up-to 9)))
    (ok (null (program-complete-p program))))
  ;; and allowed on
  (multiple-value-bind (program signals)
      (with-budget-handler (1) (program :rules (list *bounded-counting-rule*) :facts '((n 0)) :budget 9))
    (ok (equal signals '((:steps 9))))
    (ok (equal (patterns program) (counted-up-to 10)))
    (ok (eq (program-complete-p program) t))
    (ok (eql (program-steps program) 10))))

(deftest the-default-step-budget-is-the-special
  (multiple-value-bind (program signals)
      (with-budget-handler ()
        (let ((*constraint-logic-budget* 4))
          (program :rules (list *counting-rule*) :facts '((n 0)))))
    (ok (equal signals '((:steps 4))))
    (ok (equal (patterns program) (counted-up-to 4)))))

(deftest only-budgeted-relations-count
  ;; the facts of other relations are no steps, whatever their number
  (multiple-value-bind (program signals)
      (with-budget-handler ()
        (program :rules (list *bounded-counting-rule*
                              '(rule (path ?x ?y) :- (edge ?x ?y))
                              '(rule (path ?x ?z) :- (path ?x ?y) (edge ?y ?z))
                              '(rule (span ?x) :- (edge ?lo ?hi) (:where (<= ?lo ?x) (<= ?x ?hi))))
                 :facts '((n 7) (edge 1 2) (edge 2 3) (edge 3 4) (edge 4 5) (edge 5 6))
                 :budget 3))
    (ok (null signals))
    (ok (eq (program-complete-p program) t))
    (ok (eql (program-steps program) 3))
    (ok (equal (multiple-value-list (program-termination program)) '(:budget (n))))
    (ok (= 15 (length (program-facts program :relation 'path))))
    (ok (= 5 (length (program-facts program :relation 'span))))))

(deftest a-stopped-evaluation-leaves-the-strata-above-alone
  (let ((rules (list *bounded-counting-rule* '(rule (missing ?x) :- (wanted ?x) (not (n ?x)))))
        (facts '((n 0) (wanted 3) (wanted 8) (wanted 20))))
    ;; stopped at 5: (missing 8) would be derived from what is there, and does not hold in the model
    (multiple-value-bind (program signals) (with-budget-handler () (program :rules rules :facts facts :budget 5))
      (ok (equal signals '((:steps 5))))
      (ok (null (program-complete-p program)))
      (ok (equal (patterns program 'n) (counted-up-to 5)))
      (ok (null (program-facts program :relation 'missing)))
      (ok (null (holds-p program '(missing 20)))))
    (multiple-value-bind (program signals) (with-budget-handler () (program :rules rules :facts facts :budget 10))
      (ok (null signals))
      (ok (eq (program-complete-p program) t))
      (ok (equal (patterns program 'missing) '((missing 20)))))))

(deftest every-fact-of-a-stopped-program-holds
  ;; what a stopped evaluation has is part of the model
  (let* ((facts '((start a) (edge a b 1) (edge b c 1) (edge c d 1) (edge d e 1) (edge e a 1)))
         (rules '((rule (reach ?x ?t) :- (start ?x) (:where (>= ?t 0) (<= ?t 10)))
                  (rule (reach ?y ?t) :- (reach ?x ?t0) (edge ?x ?y ?d) (:where (>= ?t (+ ?t0 ?d)) (<= ?t 10)))))
         (whole (program :rules rules :facts facts :budget 100)))
    (ok (eq (program-complete-p whole) t))
    (ok (= 5 (length (program-facts whole :relation 'reach))))
    (dolist (budget '(0 1 2 3))
      (multiple-value-bind (program signals) (with-budget-handler () (program :rules rules :facts facts :budget budget))
        (ok (equal signals (list (list :steps budget))))
        (ok (null (program-complete-p program)))
        (ok (eql (program-steps program) budget))
        (ok (every (lambda (f) (covered-by-model-p whole f)) (program-facts program)))
        (ok (no-fact-covers-another-p program))))))

(deftest a-static-program-is-never-stopped
  (multiple-value-bind (program signals)
      (with-budget-handler ()
        (program :rules (append *closure-rules* *panel-rules*)
                 :facts (append *graph-facts* *panel-facts*)
                 :budget 0))
    (ok (null signals))
    (ok (eq (program-complete-p program) t))
    (ok (eql (program-steps program) 0))
    (ok (equal (multiple-value-list (program-termination program)) '(:static nil)))
    (ok (= 3 (length (program-facts program :relation 'fits))))
    (ok (eq t (holds-p program '(path 1 4))))))

;;; Example 7.1 of Jaffar and Maher (Constraint logic programming: a survey, 1994):
;;;   p(X + 1) <- p(X).   p(X) <- X >= 5.   p(X) <- X <= 5.
;;; Bottom-up, x >= 6 is covered by x >= 5 and dropped, but x <= 6 covers x <= 5, then x <= 7 covers it, and
;;; so on: covering by one fact never ends it.

(deftest-parametrize example-7-1-runs-to-the-budget
    ((budget)
     :rows '((0) (1) (4) (9)))
  (multiple-value-bind (program signals)
      (with-budget-handler ()
        (program :rules '((rule (p ?y) :- (p ?x) (:where (= ?y (+ ?x 1)))))
                 :facts '((:constrained (p ?x) (>= ?x 5)) (:constrained (p ?x) (<= ?x 5)))
                 :budget budget))
    (ok (equal signals (list (list :steps budget))))
    (ok (null (program-complete-p program)))
    (ok (eql (program-steps program) budget))
    (ok (equal (multiple-value-list (program-termination program)) '(:budget (p))))
    ;; two facts, however many steps: each new one replaced the one before
    (ok (same-facts-p (program-facts program)
                      (list (fact '(p ?x) '(>= ?x 5)) (fact '(p ?x) (list '<= '?x (+ 5 budget))))))))

(deftest example-7-1-as-rules
  ;; the two facts as rules with a constraint only
  (multiple-value-bind (program signals)
      (with-budget-handler ()
        (program :rules '((rule (p ?y) :- (p ?x) (:where (= ?y (+ ?x 1))))
                          (rule (p ?x) :- (:where (>= ?x 5)))
                          (rule (p ?x) :- (:where (<= ?x 5))))
                 :budget 6))
    (ok (equal signals '((:steps 6))))
    (ok (null (program-complete-p program)))
    (ok (= 2 (length (program-facts program))))
    (ok (no-fact-covers-another-p program))
    (ok (eq t (holds-p program '(p 1000))))
    (ok (eq t (holds-p program '(p -1000))))))

;;; Writes and the budget

(deftest each-write-has-its-own-budget
  (multiple-value-bind (program signals)
      (with-budget-handler () (program :rules (list *counting-rule*) :facts '((n 0)) :budget 2))
    (ok (equal signals '((:steps 2))))
    (ok (equal (patterns program) (counted-up-to 2)))
    ;; an exceeded budget leaves a program that takes writes; the write evaluates from nothing
    (multiple-value-bind (same signals) (with-budget-handler () (assert-fact program '(n 100) :budget 3))
      (ok (eq same program))
      (ok (equal signals '((:steps 3))))
      (ok (eql (program-steps program) 3))
      (ok (= 5 (length (program-facts program))))
      (ok (every (lambda (f) (member (second f) '(0 1 2 3 100 101 102 103))) (patterns program)))
      (ok (null (program-complete-p program))))
    (multiple-value-bind (same signals) (with-budget-handler () (retract-fact program '(n 100) :budget 1))
      (declare (ignore same))
      (ok (equal signals '((:steps 1))))
      (ok (equal (patterns program) (counted-up-to 1))))))

;;; The store's budget during evaluation

(defparameter *range-rules*
  '((rule (r ?x) :- (p ?y) (:where (>= ?x ?y) (<= ?x 10)))))

(deftest a-store-that-cannot-decide-stops-the-evaluation
  (multiple-value-bind (program signals)
      (with-budget-handler () (program :rules *range-rules* :facts '((p 0)) :store (exact-store 0)))
    (ok (equal (first signals) '(:store 0)))
    (ok (every (lambda (s) (equal s '(:store 0))) signals))
    (ok (null (program-complete-p program)))
    ;; nothing was guessed: what is there holds
    (ok (eq t (holds-p program '(p 0))))
    (ok (every (lambda (f)
                 (or (constrained-fact= f (fact '(p 0)))
                     (constrained-fact= f (fact '(r ?x) '(>= ?x 0) '(<= ?x 10)))))
               (program-facts program)))))

(deftest store-value-asks-the-store-again-with-that-budget
  (let ((asked 0))
    (let ((program (handler-bind ((constraint-logic-budget-exceeded
                                    (lambda (c)
                                      (when (eq (constraint-logic-budget-exceeded-reason c) :store)
                                        (incf asked)
                                        (store-value 100000 c)))))
                     (program :rules *range-rules* :facts '((p 0)) :store (exact-store 0)))))
      (ok (plusp asked))
      (ok (eq (program-complete-p program) t))
      (ok (same-facts-p (program-facts program)
                        (list (fact '(p 0)) (fact '(r ?x) '(>= ?x 0) '(<= ?x 10))))))))

(deftest a-store-budget-that-is-enough-is-not-reported
  (multiple-value-bind (program signals)
      (with-budget-handler () (program :rules *range-rules* :facts '((p 0)) :store (exact-store 100000)))
    (ok (null signals))
    (ok (eq (program-complete-p program) t))))

;;; The store is not asked by a ground program without constraints

(deftest a-ground-program-without-constraints-never-asks-the-store
  (let* ((store (make-counting-store))
         (rules (append *closure-rules*
                        '((rule (unreached ?x) :- (node ?x) (not (path 1 ?x)))
                          (rule (up ?x ?y) :- (edge ?x ?y) (< ?x ?y)))))
         (program (program :rules rules :facts *graph-facts* :store store)))
    (ok (zerop (counting-store-calls store)))
    (ok (equal (patterns program) (oracle-facts rules *graph-facts*)))
    (setf *sink* (list (query program '(path 1 ?y))
                       (query program '(path ?x ?x))
                       (query program '(path 1 4))
                       (holds-p program '(path 1 4))
                       (holds-p program '(path 1 1))
                       (explain program '(path 1 4))
                       (explain program '(path 1 1))
                       (why-not program '(unreached 2))
                       (why-not program '(up 4 2))))
    (assert-fact program '(edge 6 1))
    (retract-fact program '(edge 1 2))
    (ok (zerop (counting-store-calls store)))))

(deftest a-ground-program-runs-with-no-optimize-backend
  (let* ((op:*optimize-backend* nil)
         (*constraint-store* nil)
         (program (make-program :backend *backend* :rules *closure-rules* :facts *graph-facts*)))
    (ok (equal (patterns program) (oracle-facts *closure-rules* *graph-facts*)))
    (ok (eq t (holds-p program '(path 1 4))))
    (ok (typep (explain program '(path 1 4)) 'proof))))

(deftest a-constrained-program-asks-the-store-it-was-given
  (let* ((store (make-counting-store))
         (program (program :rules *panel-rules* :facts *panel-facts* :store store)))
    (ok (plusp (counting-store-calls store)))
    (ok (= 3 (length (program-facts program :relation 'fits))))
    ;; a question with a :where goes to it too
    (let ((before (counting-store-calls store)))
      (setf *sink* (query program '(fits nav left ?w) :where '((>= ?w 300))))
      (ok (> (counting-store-calls store) before)))))
