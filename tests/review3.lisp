(in-package #:constraint-logic-protocol/tests)

;;; What the independent review of 0.3.0 found, and constraint-logic-protocol#6. Expected values are worked by hand.

;;; Finding 1: a core names the equality that makes a variable an integer

(defun irreducible-core-p (store constraints core)
  "Do the rows of CORE, positions in CONSTRAINTS, with the declarations of CONSTRAINTS alone not hold together over
the integer points, and hold with any one of them left out?"
  (flet ((holds-p (positions)
           (multiple-value-bind (satisfiable-p decided-p)
               (store-satisfiable-p store (loop for constraint in constraints
                                                for position from 0
                                                when (or (member (first constraint) '(:integer :boolean))
                                                         (member position positions))
                                                  collect constraint))
             (assert decided-p)
             satisfiable-p)))
    (and (not (holds-p core))
         (loop for position in core always (holds-p (remove position core))))))

(deftest-parametrize a-core-keeps-the-equality-that-makes-a-variable-an-integer
    ((constraints core)
     :ids ("one-equality" "a-chain-of-two" "a-boolean" "coefficients")
     ;; 2x = 1 holds at x = 1/2; it does not with x = a
     ('((:integer ?a) (>= ?a 0) (<= ?a 3) (= ?x ?a) (= (* 2 ?x) 1)) '(3 4))
     ;; y = x = a
     ('((:integer ?a) (= ?x ?a) (>= ?y -9) (= ?y ?x) (= (* 2 ?y) 1)) '(1 3 4))
     ;; x is 1 or 2, not 3/2; the bound that :boolean gives as well is not needed
     ('((:boolean ?b) (>= ?b 0) (= ?x (+ ?b 1)) (= (* 2 ?x) 3)) '(2 3))
     ;; x = 3 - 2a, and x = 1/3
     ('((= (* 3 ?x) 1) (:integer ?a) (= (+ ?x (* 2 ?a)) 3)) '(0 2)))
  (dolist (store (list (exact-store) (make-store :backend (simplex) :zero-one-backend (bridge))))
    (ok (equal (multiple-value-list (store-core store constraints)) (list core t)))
    (ok (irreducible-core-p store constraints core))))

(deftest-parametrize a-core-leaves-out-an-equality-that-is-not-needed
    ((constraints core)
     :ids ("the-bounds-cross" "the-variable-is-declared-too" "the-integer-itself-fails" "one-of-two")
     ('((:integer ?a) (= ?x ?a) (>= ?x 3) (<= ?x 2)) '(2 3))
     ('((:integer ?a) (:integer ?x) (= ?x ?a) (= (* 2 ?x) 1)) '(3))
     ('((:integer ?a) (= ?x ?a) (= (* 2 ?a) 1)) '(2))
     ;; y = x, x >= 4 and y <= 3 do not hold together, whatever a is
     ('((:integer ?a) (= ?x ?a) (= ?y ?x) (>= ?x 4) (<= ?y 3)) '(2 3 4)))
  (let ((store (exact-store)))
    (ok (equal (multiple-value-list (store-core store constraints)) (list core t)))
    (ok (irreducible-core-p store constraints core))))
