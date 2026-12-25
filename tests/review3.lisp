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

;;; constraint-logic-protocol#6: the report of a form with shared structure, and a delta

(defun report-of (thunk)
  "The report of the CONSTRAINT-LOGIC-ERROR THUNK signals, on one line and with single spaces."
  (let ((report (handler-case (progn (funcall thunk) nil)
                  (constraint-logic-error (c) (let ((*print-pretty* nil)) (princ-to-string c))))))
    (and report (string-downcase report))))

(defun ends-with-p (end string)
  (let ((start (- (length string) (length end))))
    (and (<= 0 start) (string= end string :start2 start))))

(deftest a-report-prints-a-form-with-shared-structure-plainly
  ;; SBCL shares equal tails of the constants of a compiled file, so a literal rule is such a form
  (let ((*package* (find-package '#:constraint-logic-protocol/tests))
        (tail (list '?w)))
    (testing "a syntax error"
      (ok (ends-with-p "syntax error (:unsafe) in (rule (fits ?p ?s ?w) :- (panel ?p) (:where (<= 1 ?w)))"
                       (report-of (lambda ()
                                    (parse-rule `(rule (fits ?p ?s . ,tail) :- (panel ?p)
                                                       (:where (<= 1 . ,tail)))))))))
    (testing "unsupported"
      (ok (ends-with-p "not supported (:rule-kind): (next (p ?w) :- (q ?w))"
                       (report-of (lambda ()
                                    (error 'constraint-logic-unsupported
                                           :feature :rule-kind :form `(next (p . ,tail) :- (q . ,tail))))))))
    (testing "unsupported, an integer that no exact step eliminates"
      (ok (ends-with-p "(:integer-elimination): ((:integer ?w) (= ?x (* 2 ?w)) (<= 0 ?w) (<= 1 ?w))"
                       (report-of (lambda ()
                                    (canonical-fact '(p ?x) `((:integer . ,tail) (= ?x (* 2 . ,tail))
                                                              (<= 0 . ,tail) (<= 1 . ,tail))
                                                    :store (exact-store)))))))
    (testing "undecided"
      (ok (ends-with-p "the base fact (:constrained (p ?w) (<= 1 ?w)) can hold"
                       (report-of (lambda ()
                                    (error 'constraint-logic-undecided
                                           :budget 0 :form `(:constrained (p . ,tail) (<= 1 . ,tail))))))))))

(deftest a-report-of-a-circular-form-ends-and-labels-it
  (let ((spine (list 'p 1))
        (inner (list 'p 1)))
    (setf (cddr spine) spine
          (second inner) inner)
    (dolist (form (list spine inner (list 'rule spine) (cons 'rule inner)))
      (dolist (condition (list (make-condition 'constraint-logic-syntax-error :reason :malformed :form form)
                               (make-condition 'constraint-logic-unsupported :feature :rule-kind :form form)
                               (make-condition 'constraint-logic-undecided :budget 0 :form form)))
        ;; a report that does not end stops at the depth and the length, and has no label
        (let ((*print-level* 20) (*print-length* 20))
          (ok (search "#1=" (princ-to-string condition))))))))

(deftest a-report-keeps-the-callers-print-circle
  ;; who asks for labels gets them
  (let ((*print-circle* t)
        (tail (list '?w)))
    (ok (search "#1=" (princ-to-string (make-condition 'constraint-logic-syntax-error
                                                       :reason :unsafe :form `((p . ,tail) (q . ,tail))))))))

(deftest a-delta-prints-as-its-two-counts
  (let ((delta (make-delta :added (list (fact '(p 1)) (fact '(q 2)) (fact '(r ?x) '(>= ?x 1)))
                           :removed (list (fact '(p 3))))))
    (flet ((text (delta) (let ((*print-pretty* nil)) (string-downcase (prin1-to-string delta)))))
      (ok (search "delta 3 added, 1 removed" (text delta)))
      (ok (search "delta 0 added, 0 removed" (text (make-delta))))
      (ok (eql 0 (search "#<" (text delta))))
      (ng (search "(p " (text delta)))
      (ng (search "constrained-fact" (text delta))))))
