(in-package #:constraint-logic-protocol/conformance)

;;; What the independent review of the first backend found, and the decisions on it (protocol 0.1.1): names
;;; read by name, the meaning of the built-ins, the size limit, why-not in body order, the reason :incomplete,
;;; a stop that leaves the model as it was, a why-not that is not decided.

(defun refusal (thunk)
  "What THUNK is refused with: the reason of a CONSTRAINT-LOGIC-SYNTAX-ERROR or the feature of a
CONSTRAINT-LOGIC-UNSUPPORTED; NIL when it returns."
  (handler-case (progn (funcall thunk) nil)
    (constraint-logic-syntax-error (c) (constraint-logic-syntax-error-reason c))
    (constraint-logic-unsupported (c) (constraint-logic-unsupported-feature c))))

;;; NOT and the built-in operators are read by the name of the symbol

(deftest a-negation-written-with-a-keyword-agrees-with-datalog
  (let ((program (agrees-with-datalog '((rule (h ?x) :- (g ?x) (:not (b ?x)))) '((g 1) (g 2) (b 1)))))
    (ok (equal (patterns program 'h) '((h 2))))))

(deftest a-comparison-written-with-a-keyword-agrees-with-datalog
  (let ((program (agrees-with-datalog '((rule (h ?x) :- (g ?x) (:<= ?x 1))) '((g 1) (g 2)))))
    (ok (equal (patterns program 'h) '((h 1))))))

(deftest the-checks-read-a-negation-written-with-a-keyword
  (ok (eq (refusal (lambda () (program :rules '((rule (h ?x) :- (g ?x) (:not (b ?y)))) :facts '((g 1) (b 1)))))
          :unsafe))
  (ok (eq (refusal (lambda ()
                     (program :rules '((rule (h ?x) :- (c ?x) (:not (b ?x))))
                              :facts '((:constrained (c ?v) (>= ?v 0)) (b 1)))))
          :constraint-negation))
  (ok (eq (refusal (lambda ()
                     (program :rules '((rule (h ?x) :- (c ?x) (:<= ?x 1)))
                              :facts '((:constrained (c ?v) (>= ?v 0))))))
          :constraint-builtin)))

(deftest programs-written-with-keywords-agree-with-datalog
  (agrees-with-datalog '((rule (reach ?x ?y) :- (edge ?x ?y))
                         (rule (reach ?x ?z) :- (reach ?x ?y) (edge ?y ?z))
                         (rule (apart ?x ?y) :- (node ?x) (node ?y) (:/= ?x ?y) (:not (reach ?x ?y)))
                         (rule (source ?x) :- (node ?x) (:not (target ?x)))
                         (rule (target ?y) :- (edge ?x ?y) (:= ?x ?x))
                         (rule (low ?x) :- (node ?x) (:< ?x 3) (:>= ?x 1) (:not (source ?x)))
                         (rule (high ?x) :- (node ?x) (:> ?x 2) (:not (low ?x))))
                       '((node 1) (node 2) (node 3) (node 4) (node a) (edge 1 2) (edge 2 3) (edge a 1))))

(deftest a-negation-written-with-a-keyword-is-in-proofs-and-reasons
  (let ((program (program :rules '((rule (free ?x) :- (candidate ?x) (:not (taken ?x))))
                          :facts '((candidate 1) (candidate 7) (taken 7)))))
    (ok (equal (proof-negated (explain program '(free 1))) '((taken 1))))
    ;; the literal of a reason is the literal of RULE-BODY
    (ok (equal (reasons program '(free 7)) '((:negation (not (taken ?x)) 1))))))

;;; The built-ins have logic-protocol's meaning: = and /= on any two constants; the four comparisons between
;;; two rationals, by value, and between two strings, by STRING<; no other pair is ordered.

(defparameter *mixed-constants*
  '((v -1) (v 1) (v 3/2) (v 2) (v "") (v "B") (v "a") (v "ab") (v "b") (v a) (v b) (v :a) (v :b)))

(deftest-parametrize built-ins-over-mixed-constants-agree-with-datalog
    ((operator)
     :rows '((=) (/=) (<) (<=) (>) (>=) (:=) (:/=) (:<) (:<=) (:>) (:>=)))
  (agrees-with-datalog `((rule (r ?x ?y) :- (v ?x) (v ?y) (,operator ?x ?y))) *mixed-constants*))

(deftest built-ins-against-a-constant-agree-with-datalog
  (agrees-with-datalog '((rule (before-b ?x) :- (v ?x) (< ?x "b"))
                         (rule (from-a ?x) :- (v ?x) (>= ?x "a"))
                         (rule (below-two ?x) :- (v ?x) (< ?x 2))
                         (rule (is-a ?x) :- (v ?x) (= ?x "a"))
                         (rule (is-not-a ?x) :- (v ?x) (/= ?x "a"))
                         (rule (after-symbol ?x) :- (v ?x) (> ?x a)))
                       *mixed-constants*))

(deftest strings-are-ordered-and-nothing-else-but-numbers
  (let ((program (program :rules '((rule (lt ?x ?y) :- (v ?x) (v ?y) (< ?x ?y))
                                   (rule (ge ?x ?y) :- (v ?x) (v ?y) (>= ?x ?y)))
                          :facts *mixed-constants*)))
    (ok (holds-p program '(lt "a" "b")))
    (ok (holds-p program '(lt "" "B")))
    ;; by the codes of the characters: an upper-case letter is before a lower-case one
    (ok (holds-p program '(lt "B" "a")))
    (ok (holds-p program '(lt "a" "ab")))
    (ok (holds-p program '(ge "b" "ab")))
    (ok (holds-p program '(ge "a" "a")))
    (ok (not (holds-p program '(lt "b" "a"))))
    (ok (holds-p program '(lt -1 3/2)))
    (ok (holds-p program '(ge 2 2)))
    ;; a number and a string, symbols, keywords: not ordered, either way
    (dolist (pair '((1 "a") ("a" 1) (a b) (b a) (a a) (:a :b) (:b :a) (1 a) (a 1) ("a" a) (a "a")))
      (ok (not (holds-p program (cons 'lt pair))))
      (ok (not (holds-p program (cons 'ge pair)))))))

;;; The size limit: numbers that grow under the step budget

(defparameter *squaring-rule*
  '(rule (p ?x ?y) :- (p ?x ?z) (p ?z ?y)))

(defparameter *squaring-facts*
  ;; c*x <= y with c = 2; each step squares c, and each fact covers the one before
  '((:constrained (p ?x ?y) (<= (* 2 ?x) ?y) (<= ?x 0) (<= ?y 0))))

(defun largest-size (program)
  (reduce #'max (mapcar #'fact-size (program-facts program)) :initial-value 0))

(deftest numbers-that-grow-stop-at-the-size-limit
  ;; with the defaults: the step budget would let the coefficient be squared ten thousand times
  (let ((start (get-internal-real-time)))
    (multiple-value-bind (program signals)
        (with-budget-handler () (program :rules (list *squaring-rule*) :facts *squaring-facts*))
      (ok (equal signals (list (list :size *constraint-logic-size-limit*))))
      (ok (null (program-complete-p program)))
      (ok (plusp (program-steps program)))
      (ok (<= (largest-size program) *constraint-logic-size-limit*))
      (ok (no-fact-covers-another-p program))
      ;; what was derived holds: c*x <= y for the c reached, which is more than the 2 of the base fact
      (ok (holds-p program '(p -1 -3)))
      (ok (not (holds-p program '(p 1 0))))
      (ok (< (- (get-internal-real-time) start) internal-time-units-per-second)))))

(deftest store-value-gives-a-larger-size-limit
  (multiple-value-bind (stopped stopped-signals)
      (with-budget-handler () (program :rules (list *squaring-rule*) :facts *squaring-facts*))
    (multiple-value-bind (program signals)
        (with-budget-handler (5000) (program :rules (list *squaring-rule*) :facts *squaring-facts*))
      (ok (equal stopped-signals '((:size 1024))))
      ;; the allowance is the limit for the rest of the evaluation, and the limit a later signal reports
      (ok (equal signals '((:size 1024) (:size 5000))))
      (ok (null (program-complete-p program)))
      (ok (> (program-steps program) (program-steps stopped)))
      (ok (< 1024 (largest-size program)))
      (ok (<= (largest-size program) 5000)))))

(deftest a-size-limit-of-the-special-is-the-limit
  (let ((*constraint-logic-size-limit* 40))
    (multiple-value-bind (program signals)
        (with-budget-handler () (program :rules (list *squaring-rule*) :facts *squaring-facts*))
      (ok (equal signals '((:size 40))))
      (ok (<= (largest-size program) 40))
      (ok (null (program-complete-p program))))))

(deftest without-a-size-limit-the-step-budget-stops
  (let ((*constraint-logic-size-limit* nil))
    (multiple-value-bind (program signals)
        (with-budget-handler () (program :rules (list *squaring-rule*) :facts *squaring-facts* :budget 12))
      (ok (equal signals '((:steps 12))))
      (ok (eql (program-steps program) 12))
      (ok (< 1024 (largest-size program)))
      (ok (null (program-complete-p program))))))

(deftest numbers-that-stay-small-never-reach-the-size-limit
  (multiple-value-bind (program signals)
      (with-budget-handler () (program :rules (list *counting-rule*) :facts '((n 0)) :budget 30))
    (ok (equal signals '((:steps 30))))
    (ok (eql (program-steps program) 30)))
  (multiple-value-bind (program signals)
      (with-budget-handler ()
        (program :rules '((rule (fits ?p ?w) :- (min-width ?p ?lo) (:where (<= ?lo ?w) (<= ?w 320)))
                          (rule (double ?p ?y) :- (min-width ?p ?x) (:where (= ?y (* 2 ?x)))))
                 :facts '((min-width nav 200) (min-width side 120))))
    (ok (null signals))
    (ok (eq (program-complete-p program) t))))

(deftest the-size-limit-is-not-for-base-facts-or-answers
  (let ((huge (expt 2 2000)))
    (multiple-value-bind (program signals)
        (with-budget-handler ()
          (program :rules '((rule (small ?x) :- (edge ?x ?y)))
                   :facts (list (list 'big huge) (list :constrained '(wide ?x) (list '<= '?x huge)) '(edge 1 2))))
      (ok (null signals))
      (ok (eq (program-complete-p program) t))
      (ok (holds-p program (list 'big huge)))
      (ok (holds-p program '(small 1)))
      (ok (= 1 (length (query program '(wide ?x) :where (list (list '>= '?x (- huge))))))))))

;;; why-not tries the literals in the order of RULE-BODY, the head's variables bound by the atom

(deftest why-not-tries-a-test-the-head-binds-where-it-stands
  (let ((program (program :rules '((rule (s ?y) :- (< ?y 2) (g ?y))) :facts '((g 1)))))
    (ok (equal (reasons program '(s 5)) '((:builtin (< ?y 2) 0))))
    (ok (equal (reasons program '(s 0)) '((:no-match (g ?y) 1))))
    (ok (eq (reasons program '(s 1)) :holds)))
  (let ((program (program :rules '((rule (free ?x) :- (not (taken ?x)) (candidate ?x))
                                   (rule (big ?x) :- (>= ?x 3) (size ?x)))
                          :facts '((candidate 1) (candidate 7) (taken 7) (taken 8) (size 1) (size 5)))))
    ;; the test is ground where it stands and already fails there: no choice got past literal 0
    (ok (equal (reasons program '(free 8)) '((:negation (not (taken ?x)) 0))))
    (ok (equal (reasons program '(free 7)) '((:negation (not (taken ?x)) 0))))
    (ok (equal (reasons program '(big 2)) '((:builtin (>= ?x 3) 0))))
    (ok (equal (reasons program '(big 1)) '((:builtin (>= ?x 3) 0))))
    ;; the test passes, the atom after it has no fact
    (ok (equal (reasons program '(free 2)) '((:no-match (candidate ?x) 1))))
    (ok (equal (reasons program '(big 4)) '((:no-match (size ?x) 1))))
    (ok (eq (reasons program '(free 1)) :holds))
    (ok (eq (reasons program '(big 5)) :holds))))

(deftest why-not-tries-a-test-no-earlier-literal-binds-at-the-first-place-that-does
  ;; ?z of the negated atom is bound by (k ?z) only: the test is tried after it, and reported with its own index
  (let ((program (program :rules '((rule (s ?y) :- (g ?y) (not (b ?z)) (k ?z)))
                          :facts '((g 1) (b 3) (k 3)))))
    (ok (equal (reasons program '(s 1)) '((:negation (not (b ?z)) 1))))
    (ok (equal (reasons program '(s 2)) '((:no-match (g ?y) 0)))))
  (let ((program (program :rules '((rule (s ?y) :- (g ?y) (not (b ?z)) (k ?z)))
                          :facts '((g 1) (b 3)))))
    (ok (equal (reasons program '(s 1)) '((:no-match (k ?z) 2)))))
  (let ((program (program :rules '((rule (s ?y) :- (g ?y) (> ?z ?y) (k ?z)))
                          :facts '((g 1) (g 5) (k 3)))))
    (ok (eq (reasons program '(s 1)) :holds))
    (ok (equal (reasons program '(s 5)) '((:builtin (> ?z ?y) 1))))))

(deftest why-not-measures-the-furthest-literal-in-body-positions
  ;; ?z = a gets past (k ?z ?w) and fails the negation, literal 1, which is tried after it; ?z = c fails
  ;; (k ?z ?w), literal 2: the furthest literal that no choice gets past is literal 2
  (let ((program (program :rules '((rule (s ?y) :- (g ?y ?z) (not (b ?w)) (k ?z ?w)))
                          :facts '((g 1 a) (g 1 c) (k a 3) (b 3)))))
    (ok (equal (reasons program '(s 1)) '((:no-match (k ?z ?w) 2)))))
  ;; without the choice that fails at literal 2 it is the negation
  (let ((program (program :rules '((rule (s ?y) :- (g ?y ?z) (not (b ?w)) (k ?z ?w)))
                          :facts '((g 1 a) (k a 3) (b 3)))))
    (ok (equal (reasons program '(s 1)) '((:negation (not (b ?w)) 1))))))

;;; why-not on a program that is not complete

(deftest why-not-on-a-stopped-program-says-incomplete
  (let ((program (with-budget-handler ()
                   (program :rules '((rule (p ?x) :- (p ?y) (:where (= ?x (+ ?y 1)) (<= ?x 9))))
                            :facts '((p 0)) :budget 2))))
    (ok (equal (patterns program) '((p 0) (p 1) (p 2))))
    (ok (null (program-complete-p program)))
    ;; (p 3) follows in one step from (p 2), which was derived: the evaluation stopped before
    (let ((reasons (why-not-reasons (why-not program '(p 3)))))
      (ok (= 1 (length reasons)))
      (ok (eq (reason-kind (first reasons)) :incomplete))
      (ok (eq (reason-rule (first reasons)) (first (program-rules program))))
      (ok (null (reason-literal (first reasons))))
      (ok (null (reason-index (first reasons))))
      (ok (null (reason-core (first reasons)))))
    ;; every choice of (p 5) has constraints that cannot hold: the core of the first, ?y = 0
    (let ((reasons (why-not-reasons (why-not program '(p 5)))))
      (ok (= 1 (length reasons)))
      (ok (eq (reason-kind (first reasons)) :constraints))
      (ok (equal (reason-core (first reasons)) '(((= 5 (+ 0 1)) :rule 0))))
      (ok (irreducible-core-p (reason-core (first reasons)))))
    (ok (eq (reason-kind (first (why-not-reasons (why-not program '(p 12))))) :constraints))))

(deftest why-not-on-a-complete-program-is-never-incomplete
  (let ((program (program :rules '((rule (p ?x) :- (p ?y) (:where (= ?x (+ ?y 1)) (<= ?x 4))))
                          :facts '((p 0)) :budget 20)))
    (ok (eq (program-complete-p program) t))
    (dolist (atom '((p 5) (p 7) (p -1) (p 1/2)))
      (ok (equal (mapcar #'reason-kind (why-not-reasons (why-not program atom))) '(:constraints))))))

;;; A stop leaves the model as it was: no fact of a stopped program covers another

(defparameter *widening-rule*
  '(rule (q ?x ?y) :- (q ?a ?b)
    (:where (>= ?x (- ?a 1)) (<= ?x (+ ?a 1)) (>= ?y (- ?b 1)) (<= ?y (+ ?b 1)) (<= ?x ?y))))

(defun widening-stopped-after (store-budget answered)
  "The widening program on a store of STORE-BUDGET, the first ANSWERED budget signals answered with a large
allowance and the later ones declined."
  (let ((signals 0))
    (handler-bind ((constraint-logic-budget-exceeded
                     (lambda (c)
                       (when (< signals answered)
                         (incf signals)
                         (store-value 100000 c)))))
      (program :rules (list *widening-rule*) :facts '((q 2 3)) :store (exact-store store-budget) :budget 60))))

(deftest a-stopped-evaluation-leaves-no-covered-fact
  (let ((covered '())
        (stopped 0))
    (dolist (store-budget '(0 1 2 3 4))
      (dolist (answered '(0 1 2 3 4 5 6 7 8 9 10 12 16 24))
        (let ((program (widening-stopped-after store-budget answered)))
          (unless (program-complete-p program)
            (incf stopped))
          (unless (no-fact-covers-another-p program)
            (push (list store-budget answered) covered)))))
    (ok (null covered)
        (format nil "no fact covers another, whatever the handler answers~@[; it does for (store budget, ~
                     signals answered) ~S~]"
                (reverse covered)))
    ;; the handler did stop evaluations
    (ok (> stopped 20))))

;;; A why-not the backend cannot decide

(deftest a-why-not-the-store-leaves-open-is-not-decided
  (let* ((store (make-counting-store))
         (program (program :store store
                           :rules '((rule (free ?x) :- (candidate ?x) (not (taken ?x)))
                                    (rule (taken ?x) :- (range ?lo ?hi) (:where (<= ?lo ?x) (<= ?x ?hi))))
                           :facts '((range 5 9) (candidate 1) (candidate 7)))))
    (ok (equal (multiple-value-list (reasons program '(free 7))) '(((:negation (not (taken ?x)) 1)))))
    (ok (eq (nth-value 1 (why-not program '(free 7))) t))
    ;; whether (taken 7) holds is a question to the store
    (setf (counting-store-budget store) 0)
    (multiple-value-bind (answer signals values) (with-budget-handler () (why-not program '(free 7)))
      (declare (ignore answer))
      (ok (equal values '(nil nil)))
      (ok (equal signals '((:store 0)))))
    (multiple-value-bind (answer signals values) (with-budget-handler () (explain program '(free 7)))
      (declare (ignore answer))
      (ok (equal values '(nil nil)))
      (ok (equal signals '((:store 0)))))
    ;; with a new budget for the question it is decided
    (multiple-value-bind (answer signals values) (with-budget-handler (1000) (why-not program '(free 7)))
      (ok (equal signals '((:store 0))))
      (ok (eq (second values) t))
      (ok (equal (mapcar #'reason-kind (why-not-reasons answer)) '(:negation))))
    ;; a why-not that needs no answer of the store is decided
    (multiple-value-bind (answer signals values) (with-budget-handler () (why-not program '(free 2)))
      (ok (null signals))
      (ok (eq (second values) t))
      (ok (equal (mapcar #'reason-kind (why-not-reasons answer)) '(:no-match))))))
