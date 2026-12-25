(in-package #:constraint-logic-protocol/tests)

;;; Open positions and the static termination check.

(defparameter *panel-rules*
  '((rule (fits ?panel ?slot ?w) :-
     (min-width ?panel ?lo) (slot-width ?slot ?hi)
     (:where (<= ?lo ?w) (<= ?w ?hi)))
    (rule (side-by-side ?a ?b ?window) :-
     (fits ?a ?s1 ?wa) (fits ?b ?s2 ?wb) (window-width ?window ?total)
     (:where (<= (+ ?wa ?wb 8) ?total)))))

(defparameter *panel-facts*
  '((min-width nav 200) (min-width main 400)
    (slot-width left 320) (slot-width right 900)
    (window-width small 500) (window-width big 1200)))

(defparameter *closure-rules*
  '((rule (path ?x ?y) :- (edge ?x ?y))
    (rule (path ?x ?z) :- (path ?x ?y) (edge ?y ?z))))

(defparameter *counting-rule*
  '(rule (n ?y) :- (n ?x) (:where (= ?y (+ ?x 1)))))

(defparameter *reach-rules*
  '((rule (reach ?x ?t) :- (start ?x) (:where (>= ?t 0) (<= ?t 10)))
    (rule (reach ?y ?t) :- (reach ?x ?t0) (edge ?x ?y ?d) (:where (>= ?t (+ ?t0 ?d)) (<= ?t 10)))))

(deftest open-positions-of-a-constraint-variable-in-a-head
  ;; ?w is in no positive body atom: position 2 of fits is open. The head of side-by-side has only variables
  ;; that body atoms bind at positions that are not open.
  (ok (equal (open-positions *panel-rules* *panel-facts*) '((fits 2)))))

(deftest open-positions-of-base-facts-with-variables
  (ok (equal (open-positions '() '((p a ?x) (:constrained (q ?y 1) (>= ?y 0)) (r 1 2)))
             '((p 1) (q 0))))
  (ok (equal (open-positions '() (list (fact '(q ?y 1 ?z) '(>= ?y 0)) (fact '(r 1 2))))
             '((q 0 2))))
  (ok (null (open-positions '() '((r 1 2) (s a))))))

(deftest open-positions-flow-through-rules
  ;; a head variable bound only at an open position is at an open position
  (ok (equal (open-positions '((rule (r ?u ?v) :- (p ?u ?v))
                               (rule (s ?v) :- (r ?u ?v) (t ?u)))
                             '((p a ?x)))
             '((p 1) (r 1) (s 0)))))

(deftest a-position-that-is-not-open-closes-the-variable
  ;; ?y is also in (s ?y), at a position that is not open, so it is a constant there
  (ok (equal (open-positions '((rule (r ?y) :- (p a ?y) (s ?y)))
                             '((p a ?x) (s 1)))
             '((p 1))))
  ;; a negated atom or a built-in does not close it
  (ok (equal (open-positions '((rule (r ?y) :- (p a ?y)))
                             '((p a ?x) (s 1)))
             '((p 1) (r 0)))))

(deftest open-positions-of-a-number-computed-by-a-constraint
  (ok (equal (open-positions (list *counting-rule*) '((n 0))) '((n 0))))
  (ok (equal (open-positions '((rule (double ?x ?y) :- (val ?x) (:where (= ?y (* 2 ?x))))) '((val 3)))
             '((double 1)))))

(deftest open-positions-are-sorted
  ;; relations by TERM<, indexes ascending
  (ok (equal (open-positions '((rule (b ?u k ?w ?v) :- (:where (>= ?w 0) (>= ?u 0) (>= ?v 0)))
                               (rule (a ?z) :- (:where (= ?z 1))))
                             '((c ?x)))
             '((a 0) (b 0 2 3) (c 0)))))

(deftest open-positions-are-the-least-set
  ;; a cycle of rules with nothing open stays closed
  (ok (null (open-positions '((rule (p ?x) :- (q ?x)) (rule (q ?x) :- (p ?x))) '((p 1)))))
  ;; and one open position goes round it
  (ok (equal (open-positions '((rule (p ?x) :- (q ?x)) (rule (q ?x) :- (p ?x))) '((p ?v)))
             '((p 0) (q 0)))))

(deftest open-positions-take-rules-and-forms
  (ok (equal (open-positions (mapcar #'parse-rule *panel-rules*) *panel-facts*) '((fits 2))))
  (ok (equal (open-positions (list (parse-rule (first *panel-rules*)) (second *panel-rules*)) '())
             '((fits 2)))))

(deftest a-constant-in-a-head-is-not-open
  (ok (equal (open-positions '((rule (p 5 ?x) :- (:where (>= ?x 0)))) '()) '((p 1)))))

;;; CHECK-TERMINATION

(defun termination (rules &optional facts)
  (multiple-value-list (check-termination rules :facts facts)))

(deftest programs-without-recursion-are-static
  (ok (equal (termination *panel-rules* *panel-facts*) '(:static nil)))
  (ok (equal (termination '()) '(:static nil)))
  (ok (equal (termination '((rule (p ?x) :- (:where (>= ?x 0)))) '((q ?y))) '(:static nil))))

(deftest recursion-over-constants-is-static
  (ok (equal (termination *closure-rules* '((edge 1 2) (edge 2 3))) '(:static nil)))
  (ok (equal (termination '((rule (p ?x) :- (p ?x))) '((p 1))) '(:static nil)))
  ;; constraints above a recursive component that has no open position
  (ok (equal (termination (append *closure-rules*
                                  '((rule (near ?x ?d) :- (path ?x ?y) (:where (>= ?d 0) (<= ?d 5)))))
                          '((edge 1 2)))
             '(:static nil))))

(deftest recursion-through-an-open-position-needs-a-budget
  (ok (equal (termination (list *counting-rule*) '((n 0))) '(:budget (n))))
  (ok (equal (termination *reach-rules* '((start a) (edge a b 3))) '(:budget (reach))))
  ;; without facts too: the open position comes from the rules
  (ok (equal (termination (list *counting-rule*)) '(:budget (n)))))

(deftest the-facts-can-open-a-recursive-component
  (ok (equal (termination *closure-rules* '((edge 1 2))) '(:static nil)))
  (ok (equal (termination *closure-rules* '((edge 1 2) (:constrained (edge ?x 5) (>= ?x 0)))) '(:budget (path))))
  (ok (equal (termination *closure-rules* (list (fact '(edge ?x 5) '(>= ?x 0)))) '(:budget (path)))))

(deftest an-open-position-below-a-recursive-component-opens-it
  (ok (equal (termination '((rule (v ?x) :- (:where (= ?x 1)))
                            (rule (r ?x) :- (v ?x))
                            (rule (r ?x) :- (r ?x))))
             '(:budget (r)))))

(deftest budgeted-relations-are-whole-components
  ;; p has an open position, q has none; they are one recursive component
  (ok (equal (termination '((rule (p ?a ?y) :- (q ?a) (:where (>= ?y 0)))
                            (rule (q ?a) :- (p ?a ?y))
                            (rule (q ?a) :- (seed ?a))
                            (rule (above ?a) :- (q ?a)))
                          '((seed 1)))
             '(:budget (p q)))))

(deftest budgeted-relations-are-sorted
  (ok (equal (termination '((rule (up ?y) :- (up ?x) (:where (= ?y (+ ?x 1))))
                            (rule (down ?y) :- (down ?x) (:where (= ?y (- ?x 1))))
                            (rule (path ?x ?z) :- (path ?x ?y) (edge ?y ?z)))
                          '((up 0) (down 0) (edge 1 2)))
             '(:budget (down up)))))

(deftest check-termination-takes-rules-and-forms
  (ok (equal (multiple-value-list (check-termination (list (parse-rule *counting-rule*)) :facts '((n 0))))
             '(:budget (n)))))
