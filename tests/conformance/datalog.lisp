(in-package #:constraint-logic-protocol/conformance)

;;; A program with no :where is a plain Datalog program: the backend under test has the facts
;;; logic-backend-datalog has.

(defun agrees-with-datalog (rules facts)
  "Checks that the backend under test and logic-backend-datalog derive the same facts from RULES and FACTS."
  (let ((program (program :rules rules :facts facts))
        (expected (oracle-facts rules facts)))
    ;; the same atoms in the same order: on ground facts CONSTRAINED-FACT< is LOGIC-PROTOCOL:FACT<
    (ok (equal (patterns program) expected))
    (ok (every #'constrained-fact-ground-p (program-facts program)))
    (ok (every (lambda (f) (null (constrained-fact-constraints f))) (program-facts program)))
    (ok (eq (program-complete-p program) t))
    program))

(defparameter *closure-rules*
  '((rule (path ?x ?y) :- (edge ?x ?y))
    (rule (path ?x ?z) :- (path ?x ?y) (edge ?y ?z))))

(defparameter *graph-facts*
  '((edge 1 2) (edge 2 3) (edge 3 4) (edge 4 2) (edge 5 6) (edge a b) (edge b "c") (edge :k 1)
    (node 1) (node 2) (node 3) (node 4) (node 5) (node 6) (node a) (node b) (node "c") (node :k) (node 7)))

(deftest transitive-closure-agrees-with-datalog
  (let ((program (agrees-with-datalog *closure-rules* *graph-facts*)))
    (ok (eq t (holds-p program '(path 1 4))))
    (ok (eq t (holds-p program '(path 2 2))))
    (ok (eq t (holds-p program '(path :k 3))))
    (ok (eq t (holds-p program '(path a "c"))))
    (ok (null (holds-p program '(path 1 1))))
    (ok (null (holds-p program '(path 5 1))))))

(deftest a-plain-recursive-program-is-static-and-takes-no-steps
  (let ((program (program :rules *closure-rules* :facts *graph-facts*)))
    (ok (equal (multiple-value-list (program-termination program)) '(:static nil)))
    (ok (eql (program-steps program) 0))))

(deftest negation-agrees-with-datalog
  (agrees-with-datalog (append *closure-rules*
                               '((rule (reached ?y) :- (path 1 ?y))
                                 (rule (unreached ?x) :- (node ?x) (not (reached ?x)))
                                 (rule (sink ?x) :- (node ?x) (not (source ?x)))
                                 (rule (source ?x) :- (edge ?x ?y))
                                 (rule (lonely ?x) :- (sink ?x) (not (target ?x)))
                                 (rule (target ?y) :- (edge ?x ?y))))
                       *graph-facts*))

(deftest built-ins-agree-with-datalog
  (agrees-with-datalog '((rule (up ?x ?y) :- (edge ?x ?y) (< ?x ?y))
                         (rule (down ?x ?y) :- (edge ?x ?y) (> ?x ?y))
                         (rule (low ?x) :- (node ?x) (<= ?x 3))
                         (rule (high ?x) :- (node ?x) (>= ?x 3))
                         (rule (other ?x ?y) :- (node ?x) (node ?y) (/= ?x ?y) (edge ?y ?x))
                         (rule (same ?x ?y) :- (edge ?x ?z) (edge ?y ?z) (= ?x ?y))
                         (rule (named ?x) :- (node ?x) (= ?x a))
                         (rule (not-three ?x) :- (node ?x) (/= ?x 3)))
                       *graph-facts*))

(deftest same-generation-agrees-with-datalog
  (agrees-with-datalog '((rule (sg ?x ?x) :- (person ?x))
                         (rule (sg ?x ?y) :- (parent ?p ?x) (sg ?p ?q) (parent ?q ?y)))
                       '((person ann) (person bob) (person cid) (person dee) (person eve) (person fay)
                         (parent ann bob) (parent ann cid) (parent bob dee) (parent cid eve) (parent eve fay))))

(deftest rules-with-constants-and-repeated-variables-agree-with-datalog
  (agrees-with-datalog '((rule (loop ?x) :- (edge ?x ?x))
                         (rule (from-one ?y) :- (edge 1 ?y))
                         (rule (flag yes) :- (edge 1 2))
                         (rule (flag no) :- (edge 2 1))
                         (rule (pair ?x ?x) :- (node ?x) (edge ?x ?y))
                         (rule (fixed 1 "one" :one) :- (node 1)))
                       (append '((edge 9 9) (edge 1.5 2)) *graph-facts*)))

(deftest facts-without-rules-agree-with-datalog
  (agrees-with-datalog '() '((p 1) (p 1) (p 0.5) (q a "s" :k) (r)))
  (agrees-with-datalog '() '()))

(deftest-parametrize generated-programs-agree-with-datalog
    ((seed)
     :rows '((1) (2) (3) (4) (5) (6) (7) (8) (9) (10) (11) (12) (13) (14) (15) (16)))
  (multiple-value-bind (rules facts) (generated-program seed)
    (agrees-with-datalog rules facts)))

(deftest queries-on-a-plain-program-agree-with-datalog
  (let* ((rules *closure-rules*)
         (program (program :rules rules :facts *graph-facts*))
         (expected (oracle-facts rules *graph-facts*)))
    (multiple-value-bind (answers complete-p) (query program '(path 1 ?y))
      (ok (eq complete-p t))
      (ok (equal (mapcar #'constrained-fact-pattern answers)
                 (remove-if-not (lambda (f) (and (eq (first f) 'path) (eql (second f) 1))) expected))))
    (ok (equal (mapcar #'constrained-fact-pattern (query program '(path ?x ?x)))
               (remove-if-not (lambda (f) (and (eq (first f) 'path) (equal (second f) (third f)))) expected)))
    (ok (equal (mapcar #'constrained-fact-pattern (query program '(path ?x ?y)))
               (remove-if-not (lambda (f) (eq (first f) 'path)) expected)))
    ;; a :where on a plain program tests the numbers
    (ok (equal (mapcar #'constrained-fact-pattern (query program '(path 1 ?y) :where '((>= ?y 3))))
               '((path 1 3) (path 1 4))))))

(deftest writes-on-a-plain-program-agree-with-datalog
  (let ((program (program :rules *closure-rules* :facts '((edge 1 2) (edge 2 3)))))
    (assert-fact program '(edge 3 4))
    (ok (equal (patterns program) (oracle-facts *closure-rules* '((edge 1 2) (edge 2 3) (edge 3 4)))))
    (retract-fact program '(edge 2 3))
    (ok (equal (patterns program) (oracle-facts *closure-rules* '((edge 1 2) (edge 3 4)))))
    (retract-fact program '(edge 1 2))
    (retract-fact program '(edge 3 4))
    (ok (null (program-facts program)))))
