(in-package #:constraint-logic-protocol/tests)

;;; Programs, on the stand-in backend: what the front functions check, hand to a backend and do with its
;;; answers. The stand-in's model is the base facts plus its canned facts.

(defun panel-model-facts ()
  "What a backend would derive from *PANEL-FACTS* for the relation fits."
  (list (fact '(fits nav left ?w) '(>= ?w 200) '(<= ?w 320))
        (fact '(fits nav right ?w) '(>= ?w 200) '(<= ?w 900))
        (fact '(fits main right ?w) '(>= ?w 400) '(<= ?w 900))))

(defun panel-program (&rest keys)
  (apply #'stand-in-program :rules *panel-rules* :facts *panel-facts*
         (if (member :backend keys) keys (list* :backend (stand-in :extra (panel-model-facts)) keys))))

;;; MAKE-PROGRAM

(deftest make-program-hands-the-checked-program-to-the-backend
  (let* ((backend (stand-in))
         (store (exact-store))
         (program (make-program :rules *panel-rules* :facts *panel-facts* :backend backend :store store
                                :budget 7)))
    (ok (typep program 'program))
    (ok (= 1 (evaluations backend)))
    ;; checked rules
    (let ((rules (last-evaluation backend :rules)))
      (ok (= 2 (length rules)))
      (ok (every (lambda (r) (typep r 'rule)) rules))
      (ok (equal (mapcar #'rule-head rules) '((fits ?panel ?slot ?w) (side-by-side ?a ?b ?window)))))
    ;; canonical base facts
    (let ((base (last-evaluation backend :base-facts)))
      (ok (every (lambda (f) (typep f 'constrained-fact)) base))
      (ok (same-facts-p base (mapcar #'fact *panel-facts*))))
    (ok (eq (last-evaluation backend :store) store))
    (ok (eql (last-evaluation backend :budget) 7))
    ;; nothing is recursive here
    (ok (null (last-evaluation backend :budgeted)))))

(deftest program-readers
  (let* ((backend (stand-in :extra (panel-model-facts)))
         (store (exact-store))
         (program (make-program :rules *panel-rules* :facts *panel-facts* :backend backend :store store)))
    (ok (eq (program-backend program) backend))
    (ok (eq (program-store program) store))
    (ok (every (lambda (r) (typep r 'rule)) (program-rules program)))
    (ok (equal (mapcar #'rule-form (program-rules program)) *panel-rules*))
    (ok (same-facts-p (program-base-facts program) (mapcar #'fact *panel-facts*)))
    (ok (equal (multiple-value-list (program-termination program)) '(:static nil)))
    (ok (eq (program-complete-p program) t))
    (ok (eql (program-steps program) 0))))

(deftest make-program-takes-rule-objects
  (let* ((rules (mapcar #'parse-rule *panel-rules*))
         (program (stand-in-program :rules rules)))
    (ok (equal (program-rules program) rules))
    (ok (every #'eq (program-rules program) rules))))

(deftest an-empty-program
  (let* ((backend (stand-in))
         (program (make-program :backend backend :store (exact-store))))
    (ok (= 1 (evaluations backend)))
    (ok (null (program-rules program)))
    (ok (null (program-base-facts program)))
    (ok (null (program-facts program)))))

(deftest program-facts-are-the-backends-sorted
  (let* ((program (panel-program))
         (facts (program-facts program)))
    (ok (= 9 (length facts)))
    (ok (same-facts-p facts (append (mapcar #'fact *panel-facts*) (panel-model-facts))))
    (ok (loop for (a b) on facts while b always (constrained-fact< a b)))
    (ok (same-facts-p (program-facts program :relation 'fits) (panel-model-facts)))
    (ok (equal (fact-forms (program-facts program :relation 'min-width))
               '(((min-width main 400)) ((min-width nav 200)))))
    (ok (null (program-facts program :relation 'nothing)))))

(deftest completeness-and-steps-are-the-backends
  (let ((program (stand-in-program :rules (list *counting-rule*) :facts '((n 0))
                                   :backend (stand-in :complete-p nil :steps 3))))
    (ok (null (program-complete-p program)))
    (ok (eql (program-steps program) 3))))

;;; Base facts

(deftest base-facts-are-kept-in-canonical-form
  (let ((program (stand-in-program
                  :facts (list '(tag a)
                               '(any ?x)
                               '(:constrained (p ?x) (<= 0 ?x) (<= ?x 5))
                               '(:constrained (n ?y) (= ?y (+ 3 1)))
                               '(:constrained (same ?a ?b) (= ?a ?b))
                               '(ratio 0.5)
                               (fact '(q ?z) '(<= (* 2 ?z) 3))))))
    (ok (same-facts-p (program-base-facts program)
                      (list (fact '(tag a))
                            (fact '(any ?x))
                            (fact '(p ?x) '(>= ?x 0) '(<= ?x 5))
                            (fact '(n 4))
                            (fact '(same ?a ?a))
                            (fact '(ratio 1/2))
                            (fact '(q ?z) '(<= ?z 3/2)))))))

(deftest equal-base-facts-are-one
  (let ((program (stand-in-program :facts '((p 1) (p 1)
                                            (n 4) (:constrained (n ?y) (= ?y 4))
                                            (:constrained (r ?x) (>= ?x 0)) (:constrained (r ?v) (<= 0 ?v))))))
    (ok (same-facts-p (program-base-facts program)
                      (list (fact '(p 1)) (fact '(n 4)) (fact '(r ?x) '(>= ?x 0)))))))

(deftest a-base-fact-that-cannot-hold-is-refused
  (let ((backend (stand-in)))
    (ok (eq :infeasible-fact
            (syntax-reason (stand-in-program :backend backend
                                             :facts '((p 1) (:constrained (p ?x) (>= ?x 3) (<= ?x 2)))))))
    (ok (eq :infeasible-fact
            (syntax-reason (stand-in-program :backend backend :facts '((:constrained (p ?x) (>= ?x wide)))))))
    (ok (zerop (evaluations backend)))))

(deftest-parametrize malformed-base-facts
    ((facts)
     :rows '(((42))
             (((p (f 1))))
             ((("p" 1)))
             (((:constrained (p ?x) (between ?x 1 2))))
             (((:constrained (p ?x) 5)))))
  (let ((backend (stand-in)))
    (ok (eq :malformed (syntax-reason (stand-in-program :backend backend :facts facts))))
    (ok (zerop (evaluations backend)))))

(deftest constraints-of-base-facts-are-checked-as-those-of-rules
  (let ((backend (stand-in)))
    (ok (eq :non-linear
            (syntax-reason (stand-in-program :backend backend
                                             :facts '((:constrained (p ?x ?y) (<= (* ?x ?y) 1)))))))
    (ok (eq :strict-inequality
            (unsupported-feature (stand-in-program :backend backend :facts '((:constrained (p ?x) (< ?x 1)))))))
    (ok (zerop (evaluations backend)))))

;;; The budget and the budgeted relations

(deftest the-step-budget-of-a-write
  (ok (integerp *constraint-logic-budget*))
  (ok (not (minusp *constraint-logic-budget*)))
  (let ((backend (stand-in)))
    (let ((*constraint-logic-budget* 42))
      (stand-in-program :backend backend :rules (list *counting-rule*) :facts '((n 0))))
    (ok (eql (last-evaluation backend :budget) 42))
    (stand-in-program :backend backend :rules (list *counting-rule*) :facts '((n 0)) :budget 0)
    (ok (eql (last-evaluation backend :budget) 0))))

(deftest the-backend-is-told-the-budgeted-relations
  (let ((backend (stand-in)))
    (let ((program (stand-in-program :backend backend :rules (list *counting-rule*) :facts '((n 0)))))
      (ok (equal (last-evaluation backend :budgeted) '(n)))
      (ok (equal (multiple-value-list (program-termination program)) '(:budget (n)))))
    (stand-in-program :backend backend :rules *closure-rules* :facts '((edge 1 2)))
    (ok (null (last-evaluation backend :budgeted)))
    (stand-in-program :backend backend :rules *closure-rules*
                                       :facts '((edge 1 2) (:constrained (edge ?x 5) (>= ?x 0))))
    (ok (equal (last-evaluation backend :budgeted) '(path)))))

;;; Checks before evaluation

(deftest a-rule-that-is-refused-stops-make-program
  (let ((backend (stand-in)))
    (ok (eq :unsafe (syntax-reason (stand-in-program :backend backend :rules '((rule (p ?x ?y) :- (q ?x)))))))
    (ok (eq :malformed (syntax-reason (stand-in-program :backend backend :rules '(42)))))
    (ok (eq :non-linear
            (syntax-reason (stand-in-program :backend backend
                                             :rules '((rule (p ?x) :- (q ?x ?y) (:where (<= (* ?x ?y) 1))))))))
    (ok (eq :strict-inequality
            (unsupported-feature (stand-in-program :backend backend
                                                   :rules '((rule (p ?x) :- (q ?x) (:where (< ?x 1))))))))
    (ok (zerop (evaluations backend)))))

(deftest negation-of-a-variable-that-can-be-a-constraint-variable-is-refused
  (let ((backend (stand-in))
        (rules '((rule (q ?x) :- (m ?x) (not (p ?x))))))
    ;; position 0 of m is open: a base fact has a variable there
    (multiple-value-bind (feature form)
        (unsupported-feature (stand-in-program :backend backend :rules rules :facts '((m ?v) (p 1))))
      (ok (eq feature :constraint-negation))
      (ok (equal form '(not (p ?x)))))
    ;; a head that computes a number
    (ok (eq :constraint-negation
            (unsupported-feature
              (stand-in-program :backend backend
                                :rules (append '((rule (m ?y) :- (seed ?x) (:where (= ?y (+ ?x 1))))) rules)
                                :facts '((seed 1) (p 1))))))
    (ok (zerop (evaluations backend)))
    ;; with m over constants the same rule is accepted
    (stand-in-program :backend backend :rules rules :facts '((m 1) (p 1)))
    (ok (= 1 (evaluations backend)))))

(deftest negation-over-a-constrained-relation-is-allowed-on-constants
  ;; p has an open position, but the variable of (not (p ?x)) is bound by m to a constant
  (let ((backend (stand-in)))
    (stand-in-program :backend backend
                      :rules '((rule (p ?x) :- (:where (>= ?x 5)))
                               (rule (q ?x) :- (m ?x) (not (p ?x))))
                      :facts '((m 1) (m 7)))
    (ok (= 1 (evaluations backend)))))

(deftest a-built-in-on-a-variable-that-can-be-a-constraint-variable-is-refused
  (let ((backend (stand-in)))
    (multiple-value-bind (feature form)
        (unsupported-feature
          (stand-in-program :backend backend
                            :rules (list *counting-rule* '(rule (big ?x) :- (n ?x) (>= ?x 3)))
                            :facts '((n 0))))
      (ok (eq feature :constraint-builtin))
      (ok (equal form '(>= ?x 3))))
    (ok (eq :constraint-builtin
            (unsupported-feature
              (stand-in-program :backend backend
                                :rules '((rule (wide ?p) :- (fits ?p ?s ?w) (< 300 ?w)))
                                :facts '((:constrained (fits nav left ?w) (>= ?w 200) (<= ?w 320)))))))
    (ok (zerop (evaluations backend)))
    ;; on constants a built-in is a test
    (stand-in-program :backend backend
                      :rules '((rule (big ?x) :- (size ?x) (>= ?x 3)))
                      :facts '((size 1) (size 5)))
    (ok (= 1 (evaluations backend)))))

(deftest unstratifiable-programs-pass-logic-protocols-condition-through
  (let ((backend (stand-in)))
    (ok (signals (setf *sink* (stand-in-program :backend backend
                                                :rules '((rule (p ?x) :- (d ?x) (not (q ?x)))
                                                         (rule (q ?x) :- (d ?x) (not (p ?x))))
                                                :facts '((d 1))))
                 'lp:logic-unstratifiable))
    (ok (zerop (evaluations backend)))))

;;; :termination :static

(deftest termination-static-refuses-a-program-that-needs-a-budget
  (let ((backend (stand-in)))
    (ok (signals (setf *sink* (stand-in-program :backend backend :rules (list *counting-rule*) :facts '((n 0))
                                                :termination :static))
                 'constraint-logic-unbounded-recursion))
    (ok (equal (handler-case (stand-in-program :backend backend :rules (list *counting-rule*) :facts '((n 0))
                                               :termination :static)
                 (constraint-logic-unbounded-recursion (c)
                   (constraint-logic-unbounded-recursion-relations c)))
               '(n)))
    (ok (zerop (evaluations backend)))))

(deftest termination-static-continue-goes-on-under-the-budget
  (let* ((backend (stand-in))
         (restarts '())
         (program (handler-bind ((constraint-logic-unbounded-recursion
                                   (lambda (c)
                                     (push (and (find-restart 'continue c) t) restarts)
                                     (invoke-restart (find-restart 'continue c)))))
                    (stand-in-program :backend backend :rules (list *counting-rule*) :facts '((n 0))
                                      :termination :static :budget 5))))
    (ok (equal restarts '(t)))
    (ok (typep program 'program))
    (ok (= 1 (evaluations backend)))
    (ok (equal (last-evaluation backend :budgeted) '(n)))
    (ok (eql (last-evaluation backend :budget) 5))))

(deftest termination-static-accepts-a-static-program
  (let ((backend (stand-in)))
    (stand-in-program :backend backend :rules *panel-rules* :facts *panel-facts* :termination :static)
    (stand-in-program :backend backend :rules *closure-rules* :facts '((edge 1 2)) :termination :static)
    (ok (= 2 (evaluations backend)))))

;;; The backend

(deftest no-backend-is-an-error-with-use-backend
  (let ((*constraint-logic-backend* nil))
    (ok (signals (setf *sink* (make-program :rules *closure-rules* :facts '((edge 1 2)) :store (exact-store)))
                 'constraint-logic-no-backend))
    (let* ((backend (stand-in))
           (program (handler-bind ((constraint-logic-no-backend (lambda (c) (use-backend backend c))))
                      (make-program :rules *closure-rules* :facts '((edge 1 2)) :store (exact-store)))))
      (ok (typep program 'program))
      (ok (eq (program-backend program) backend))
      (ok (= 1 (evaluations backend))))))

(deftest the-default-backend-is-the-special
  (let* ((backend (stand-in))
         (*constraint-logic-backend* backend))
    (ok (eq (default-backend) backend))
    (let ((program (make-program :facts '((p 1)) :store (exact-store))))
      (ok (eq (program-backend program) backend))
      (ok (= 1 (evaluations backend)))))
  (let ((*constraint-logic-backend* nil))
    (ok (null (default-backend))))
  ;; :backend wins over the special
  (let* ((mine (stand-in))
         (*constraint-logic-backend* (stand-in))
         (program (make-program :facts '((p 1)) :backend mine :store (exact-store))))
    (ok (eq (program-backend program) mine))
    (ok (zerop (evaluations *constraint-logic-backend*)))))

(deftest the-default-store-of-a-program
  (let* ((store (exact-store))
         (*constraint-store* store)
         (program (make-program :backend (stand-in) :facts '((p 1)))))
    (ok (eq (program-store program) store)))
  ;; a ground program needs no optimize backend at all
  (let* ((*constraint-store* nil)
         (op:*optimize-backend* nil)
         (program (make-program :backend (stand-in) :rules *closure-rules* :facts '((edge 1 2) (edge 2 3)))))
    (ok (typep (program-store program) 'store))
    (ok (eq t (holds-p program '(edge 1 2))))
    (ok (null (holds-p program '(edge 2 1))))
    (ok (equal (fact-forms (query program '(edge ?x 3))) '(((edge 2 3)))))))

;;; Writes

(deftest assert-fact-adds-a-base-fact-and-evaluates
  (let* ((backend (stand-in))
         (program (stand-in-program :backend backend :rules *panel-rules* :facts *panel-facts*)))
    (ok (eq (assert-fact program '(min-width side 100)) program))
    (ok (= 2 (evaluations backend)))
    (ok (same-facts-p (program-base-facts program)
                      (mapcar #'fact (cons '(min-width side 100) *panel-facts*))))
    ;; the backend is given the whole program again
    (ok (same-facts-p (last-evaluation backend :base-facts) (program-base-facts program)))
    (ok (= 2 (length (last-evaluation backend :rules))))
    (ok (eq t (holds-p program '(min-width side 100))))))

(deftest assert-fact-with-constraints
  (let ((program (stand-in-program :rules *panel-rules* :facts *panel-facts*)))
    (assert-fact program '(fits wide left ?w) :where '((<= 500 ?w) (<= ?w 800)))
    (assert-fact program '(n ?y) :where '((= ?y 4)))
    (assert-fact program '(any ?z))
    (ok (member (fact '(fits wide left ?w) '(>= ?w 500) '(<= ?w 800)) (program-base-facts program)
                :test #'constrained-fact=))
    (ok (member (fact '(n 4)) (program-base-facts program) :test #'constrained-fact=))
    (ok (member (fact '(any ?z)) (program-base-facts program) :test #'constrained-fact=))
    (ok (= 9 (length (program-base-facts program))))))

(deftest assert-fact-budget
  (let* ((backend (stand-in))
         (program (stand-in-program :backend backend :rules (list *counting-rule*) :facts '((n 0)) :budget 5)))
    (assert-fact program '(n 100) :budget 3)
    (ok (eql (last-evaluation backend :budget) 3))
    (let ((*constraint-logic-budget* 11))
      (retract-fact program '(n 100) :budget nil))
    (ok (eql (last-evaluation backend :budget) 11))
    (ok (equal (last-evaluation backend :budgeted) '(n)))))

(deftest asserting-a-base-fact-again-changes-nothing
  (let ((program (stand-in-program :facts '((p 1) (:constrained (r ?x) (>= ?x 0))))))
    (ok (eq (assert-fact program '(p 1)) program))
    (ok (eq (assert-fact program '(r ?v) :where '((<= 0 ?v))) program))
    (ok (same-facts-p (program-base-facts program) (list (fact '(p 1)) (fact '(r ?x) '(>= ?x 0)))))
    (ok (= 2 (length (program-facts program))))))

(deftest retract-fact-removes-a-base-fact-and-evaluates
  (let* ((backend (stand-in))
         (program (stand-in-program :backend backend
                                    :facts '((p 1) (p 2) (:constrained (r ?x) (>= ?x 0) (<= ?x 9))))))
    (ok (eq (retract-fact program '(p 1)) program))
    (ok (= 2 (evaluations backend)))
    (ok (same-facts-p (program-base-facts program) (list (fact '(p 2)) (fact '(r ?x) '(>= ?x 0) '(<= ?x 9)))))
    (ok (same-facts-p (last-evaluation backend :base-facts) (program-base-facts program)))
    (ok (null (holds-p program '(p 1))))
    ;; a constrained fact is retracted with its constraints, whatever the names and the wording
    (retract-fact program '(r ?v) :where '((<= ?v 9) (<= 0 ?v)))
    (ok (same-facts-p (program-base-facts program) (list (fact '(p 2)))))))

(deftest retracting-what-is-not-a-base-fact-changes-nothing
  (let ((program (stand-in-program :facts '((p 1) (:constrained (r ?x) (>= ?x 0) (<= ?x 9))))))
    (ok (eq (retract-fact program '(p 7)) program))
    (ok (eq (retract-fact program '(q 1)) program))
    ;; the same pattern under other constraints is another fact
    (ok (eq (retract-fact program '(r ?x) :where '((>= ?x 0) (<= ?x 8))) program))
    (ok (eq (retract-fact program '(r ?x)) program))
    (ok (same-facts-p (program-base-facts program) (list (fact '(p 1)) (fact '(r ?x) '(>= ?x 0) '(<= ?x 9)))))
    (ok (= 2 (length (program-facts program))))))

;;; Writes are atomic for errors

(defun program-state (program)
  (list (fact-forms (program-base-facts program))
        (fact-forms (program-facts program))
        (mapcar #'rule-form (program-rules program))
        (multiple-value-list (program-termination program))
        (program-complete-p program)
        (program-steps program)))

(deftest a-write-that-is-refused-leaves-the-program-as-it-was
  (let* ((backend (stand-in))
         (program (stand-in-program :backend backend
                                    :rules '((rule (q ?x) :- (m ?x) (not (p ?x))))
                                    :facts '((m 1) (p 1))))
         (before (program-state program)))
    ;; a fact that cannot hold
    (ok (eq :infeasible-fact (syntax-reason (assert-fact program '(m ?x) :where '((>= ?x 3) (<= ?x 2))))))
    (ok (equal (program-state program) before))
    ;; a malformed fact
    (ok (eq :malformed (syntax-reason (assert-fact program '(m (f 1))))))
    (ok (equal (program-state program) before))
    ;; a fact that opens position 0 of m, which makes the rule's negation one of a constraint variable
    (ok (eq :constraint-negation (unsupported-feature (assert-fact program '(m ?v) :where '((>= ?v 0))))))
    (ok (equal (program-state program) before))
    (ok (= 1 (evaluations backend)))
    ;; the program still takes writes
    (assert-fact program '(m 2))
    (ok (= 2 (evaluations backend)))
    (ok (eq t (holds-p program '(m 2))))))

(deftest an-error-of-the-backend-leaves-the-program-as-it-was
  (let* ((fail nil)
         (backend (stand-in :on-evaluate (lambda () (when fail (error "stand-in: evaluation failed")))))
         (program (stand-in-program :backend backend :facts '((p 1))))
         (before (program-state program)))
    (setf fail t)
    (ok (signals (assert-fact program '(p 2)) 'simple-error))
    (ok (equal (program-state program) before))
    (ok (signals (retract-fact program '(p 1)) 'simple-error))
    (ok (equal (program-state program) before))
    (setf fail nil)
    (assert-fact program '(p 2))
    (ok (eq t (holds-p program '(p 2))))))

(deftest termination-static-holds-for-later-writes
  (let* ((backend (stand-in))
         (program (stand-in-program :backend backend :rules *closure-rules* :facts '((edge 1 2))
                                    :termination :static))
         (before (program-state program)))
    ;; a fact with a variable opens position 0 of edge, and with it the recursive path
    (ok (signals (assert-fact program '(edge ?x 5) :where '((>= ?x 0))) 'constraint-logic-unbounded-recursion))
    (ok (equal (program-state program) before))
    (ok (= 1 (evaluations backend)))
    (handler-bind ((constraint-logic-unbounded-recursion
                     (lambda (c) (invoke-restart (find-restart 'continue c)))))
      (assert-fact program '(edge ?x 5) :where '((>= ?x 0))))
    (ok (= 2 (evaluations backend)))
    (ok (equal (last-evaluation backend :budgeted) '(path)))
    (ok (equal (multiple-value-list (program-termination program)) '(:budget (path))))
    (ok (= 2 (length (program-base-facts program))))))

;;; QUERY, on the stand-in's model

(defun query-program (&rest keys)
  "A program whose model is these facts."
  (apply #'stand-in-program
         :facts '((:constrained (fits nav left ?w) (>= ?w 200) (<= ?w 320))
                  (:constrained (fits main right ?w) (>= ?w 400) (<= ?w 900))
                  (n 0) (n 1) (n 2) (n 3)
                  (tag a) (tag 7)
                  (:constrained (pair ?a ?b) (<= ?a ?b)))
         keys))

(defun answers (program pattern &rest keys)
  (fact-forms (apply #'query program pattern keys)))

(deftest query-answers-are-constrained-facts-over-the-querys-variables
  (let ((program (query-program)))
    (multiple-value-bind (answers complete-p) (query program '(fits nav left ?w))
      (ok (eq complete-p t))
      (ok (every (lambda (a) (typep a 'constrained-fact)) answers))
      (ok (equal (fact-forms answers) '(((fits nav left ?w) (>= ?w 200) (<= ?w 320))))))
    ;; the names are the query's, not the fact's
    (ok (equal (answers program '(fits nav left ?width))
               '(((fits nav left ?width) (>= ?width 200) (<= ?width 320)))))))

(deftest query-where-narrows-an-answer
  (let ((program (query-program)))
    (ok (equal (answers program '(fits nav left ?w) :where '((>= ?w 300)))
               '(((fits nav left ?w) (>= ?w 300) (<= ?w 320)))))
    (ok (equal (answers program '(fits nav left ?w) :where '((<= (* 2 ?w) 500) (>= ?w 0)))
               '(((fits nav left ?w) (>= ?w 200) (<= ?w 250)))))
    ;; down to one value: the variable becomes the number
    (ok (equal (answers program '(fits nav left ?w) :where '((>= ?w 320)))
               '(((fits nav left 320)))))
    ;; an answer that cannot hold is left out
    (ok (null (answers program '(fits nav left ?w) :where '((>= ?w 321)))))))

(deftest query-variables-take-the-constants-of-the-facts
  (let ((program (query-program)))
    (ok (equal (answers program '(fits ?p ?s ?w) :where '((>= ?w 600)))
               '(((fits main right ?w) (>= ?w 600) (<= ?w 900)))))
    (ok (equal (answers program '(fits ?p ?s ?w))
               '(((fits main right ?w) (>= ?w 400) (<= ?w 900))
                 ((fits nav left ?w) (>= ?w 200) (<= ?w 320)))))
    (ok (equal (answers program '(n ?x)) '(((n 0)) ((n 1)) ((n 2)) ((n 3)))))
    (ok (equal (answers program '(n ?x) :where '((>= ?x 2))) '(((n 2)) ((n 3)))))
    (ok (equal (answers program '(n ?x) :where '((= ?x (+ 1 1)))) '(((n 2)))))
    (ok (equal (answers program '(tag ?t)) '(((tag 7)) ((tag a)))))))

(deftest query-of-a-ground-atom
  (let ((program (query-program)))
    (ok (equal (answers program '(fits nav left 250)) '(((fits nav left 250)))))
    (ok (null (answers program '(fits nav left 150))))
    (ok (null (answers program '(fits nav right 250))))
    (ok (equal (answers program '(n 2)) '(((n 2)))))
    (ok (null (answers program '(n 9))))
    (ok (equal (answers program '(tag a)) '(((tag a)))))))

(deftest query-where-over-a-constant-that-is-not-a-number-does-not-hold
  (let ((program (query-program)))
    (ok (equal (answers program '(tag ?t) :where '((>= ?t 0))) '(((tag 7)))))
    (ok (null (answers program '(tag ?t) :where '((>= ?t 8)))))))

(deftest query-with-numbers-and-repeated-variables-in-the-pattern
  (let ((program (query-program)))
    (ok (equal (answers program '(pair ?x ?y)) '(((pair ?x ?y) (<= (+ (* 1 ?x) (* -1 ?y)) 0)))))
    (ok (equal (answers program '(pair ?x 5)) '(((pair ?x 5) (<= ?x 5)))))
    (ok (equal (answers program '(pair 3 ?y)) '(((pair 3 ?y) (>= ?y 3)))))
    (ok (equal (answers program '(pair 2 3)) '(((pair 2 3)))))
    (ok (null (answers program '(pair 3 2))))
    (ok (equal (answers program '(pair ?x ?x)) '(((pair ?x ?x)))))
    (ok (equal (answers program '(pair ?x ?y) :where '((>= ?x 1) (<= ?y 1))) '(((pair 1 1)))))
    ;; a variable of the query against a symbol and against a number
    (ok (null (answers program '(tag ?x) :where '((= ?x 8)))))
    (ok (null (answers program '(pair a ?y))))))

(deftest query-leaves-out-an-answer-another-covers
  ;; a model no backend would return: two facts that overlap. Their answers under the :where are the same.
  (let ((program (stand-in-program
                  :backend (stand-in :extra (list (fact '(span ?x) '(>= ?x 0) '(<= ?x 10))
                                                  (fact '(span ?x) '(>= ?x 5) '(<= ?x 20)))))))
    (ok (equal (answers program '(span ?v) :where '((>= ?v 6) (<= ?v 8)))
               '(((span ?v) (>= ?v 6) (<= ?v 8)))))
    (ok (equal (answers program '(span 7)) '(((span 7)))))
    ;; one answer inside the other
    (ok (equal (answers program '(span ?v) :where '((>= ?v 4) (<= ?v 9)))
               '(((span ?v) (>= ?v 4) (<= ?v 9)))))
    ;; neither covers the other
    (ok (equal (answers program '(span ?v))
               '(((span ?v) (>= ?v 0) (<= ?v 10)) ((span ?v) (>= ?v 5) (<= ?v 20)))))))

(deftest query-answers-are-sorted
  (let* ((program (query-program))
         (answers (query program '(fits ?p ?s ?w))))
    (ok (= 2 (length answers)))
    (ok (loop for (a b) on answers while b always (constrained-fact< a b)))))

(deftest query-second-value-is-the-programs-completeness
  (ok (eq t (nth-value 1 (query (query-program) '(n ?x)))))
  (let ((program (query-program :backend (stand-in :complete-p nil :steps 4))))
    (multiple-value-bind (answers complete-p) (query program '(n ?x))
      (ok (= 4 (length answers)))
      (ok (null complete-p)))))

(deftest query-refuses-what-rules-refuse
  (let ((program (query-program)))
    (ok (eq :strict-inequality (unsupported-feature (query program '(n ?x) :where '((< ?x 2))))))
    (ok (eq :non-linear (syntax-reason (query program '(pair ?x ?y) :where '((<= (* ?x ?y) 2))))))
    (ok (eq :malformed (syntax-reason (query program '(n ?x) :where '((between ?x 1 2))))))
    (ok (eq :malformed (syntax-reason (query program 42))))))

(deftest query-asks-the-backend-for-nothing-but-the-facts
  (let* ((backend (stand-in))
         (program (query-program :backend backend)))
    (setf *sink* (query program '(fits ?p ?s ?w) :where '((>= ?w 300))))
    (ok (= 1 (evaluations backend)))
    (ok (null (stand-in-explained backend)))
    (ok (null (stand-in-asked-why-not backend)))))

(defun call-recording-budgets (thunk &optional allowance)
  "The values of THUNK as a list, and (reason budget) of each CONSTRAINT-LOGIC-BUDGET-EXCEEDED, each answered
with STORE-VALUE and ALLOWANCE when that is given."
  (let ((signals '()))
    (let ((values (multiple-value-list
                   (handler-bind ((constraint-logic-budget-exceeded
                                    (lambda (c)
                                      (push (list (constraint-logic-budget-exceeded-reason c)
                                                  (constraint-logic-budget-exceeded-budget c))
                                            signals)
                                      (when allowance (store-value allowance c)))))
                     (funcall thunk)))))
      (values values (reverse signals)))))

(deftest query-with-a-store-that-cannot-decide
  (let* ((store (make-counting-store))
         (program (query-program :store store)))
    ;; from here on the store decides nothing
    (setf (counting-store-budget store) 0)
    ;; not handled: the answer in question is left out, and the answers are not complete
    (multiple-value-bind (values signals)
        (call-recording-budgets (lambda () (query program '(fits nav left ?w) :where '((>= ?w 300)))))
      (ok (equal signals '((:store 0))))
      (ok (equal values '(nil nil))))
    ;; STORE-VALUE asks the question again with that budget
    (multiple-value-bind (values signals)
        (call-recording-budgets (lambda () (query program '(fits nav left ?w) :where '((>= ?w 300)))) 100000)
      (ok (plusp (length signals)))
      (ok (every (lambda (s) (equal s '(:store 0))) signals))
      (ok (equal (fact-forms (first values)) '(((fits nav left ?w) (>= ?w 300) (<= ?w 320)))))
      (ok (eq (second values) t)))
    ;; a query that needs no store is not touched by it
    (multiple-value-bind (values signals) (call-recording-budgets (lambda () (query program '(n ?x))))
      (ok (null signals))
      (ok (= 4 (length (first values))))
      (ok (eq (second values) t)))))

;;; HOLDS-P

(deftest holds-p-is-covering-by-a-fact-of-the-model
  (let ((program (query-program)))
    (ok (eq t (holds-p program '(fits nav left 250))))
    (ok (eq t (holds-p program '(fits nav left 200))))
    (ok (eq t (holds-p program '(fits nav left 320))))
    (ok (eq t (holds-p program '(fits nav left 250.5))))
    (ok (null (holds-p program '(fits nav left 199))))
    (ok (null (holds-p program '(fits nav left 321))))
    (ok (null (holds-p program '(fits nav right 250))))
    (ok (null (holds-p program '(fits nav left wide))))
    (ok (eq t (holds-p program '(n 2))))
    (ok (null (holds-p program '(n 4))))
    (ok (eq t (holds-p program '(tag a))))
    (ok (null (holds-p program '(tag b))))
    (ok (eq t (holds-p program '(pair 2 3))))
    (ok (eq t (holds-p program '(pair 3 3))))
    (ok (null (holds-p program '(pair 3 2))))
    (ok (null (holds-p program '(unknown 1))))))

(deftest holds-p-takes-a-ground-atom
  (let ((program (query-program)))
    (multiple-value-bind (reason form) (syntax-reason (holds-p program '(fits nav left ?w)))
      (ok (eq reason :not-ground))
      (ok (equal form '(fits nav left ?w))))
    (ok (eq :not-ground (syntax-reason (holds-p program '(n ?x)))))))

(deftest holds-p-answers-from-an-incomplete-program
  (let ((program (query-program :backend (stand-in :complete-p nil))))
    (ok (eq t (holds-p program '(n 2))))
    (ok (null (holds-p program '(n 4))))))

;;; EXPLAIN and WHY-NOT: the protocol decides which fact, the backend explains

(deftest explain-asks-the-backend-about-the-fact-of-the-model-that-covers
  (let* ((backend (stand-in))
         (program (query-program :backend backend))
         (proof (explain program '(fits nav left 250))))
    (ok (typep proof 'proof))
    (ok (constrained-fact= (proof-fact proof) (fact '(fits nav left ?w) '(>= ?w 200) '(<= ?w 320))))
    (ok (= 1 (length (stand-in-explained backend))))
    ;; it is a fact of the model itself
    (ok (member (first (stand-in-explained backend)) (program-facts program) :test #'eq))
    (ok (null (stand-in-asked-why-not backend)))))

(deftest explain-of-a-ground-fact-of-the-model
  (let* ((program (query-program))
         (proof (explain program '(n 2))))
    (ok (typep proof 'proof))
    (ok (equal (fact-form (proof-fact proof)) '((n 2))))))

(deftest explain-takes-a-constrained-fact
  (let* ((backend (stand-in))
         (program (query-program :backend backend)))
    (let ((proof (explain program (fact '(fits nav left ?v) '(>= ?v 250) '(<= ?v 300)))))
      (ok (typep proof 'proof))
      (ok (constrained-fact= (proof-fact proof) (fact '(fits nav left ?w) '(>= ?w 200) '(<= ?w 320)))))
    ;; a constrained fact that no fact of the model covers: NIL, and the backend is not asked
    (ok (null (explain program (fact '(fits nav left ?v) '(>= ?v 250) '(<= ?v 400)))))
    (ok (null (explain program (fact '(fits nav right ?v) '(>= ?v 250) '(<= ?v 300)))))
    (ok (= 1 (length (stand-in-explained backend))))
    (ok (null (stand-in-asked-why-not backend)))))

(deftest explain-is-about-the-first-covering-fact-in-model-order
  (let* ((wide (fact '(span ?x) '(>= ?x 0) '(<= ?x 10)))
         (late (fact '(span ?x) '(>= ?x 5) '(<= ?x 20)))
         (program (stand-in-program :backend (stand-in :extra (list late wide))))
         (first-in-order (first (program-facts program :relation 'span))))
    ;; 7 is in both; 3 and 15 are in one each
    (ok (eq (proof-fact (explain program '(span 7))) first-in-order))
    (ok (eq (proof-fact (explain program '(span 3))) wide))
    (ok (eq (proof-fact (explain program '(span 15))) late))))

(deftest explain-of-a-ground-atom-that-does-not-hold-is-its-why-not
  (let* ((backend (stand-in))
         (program (query-program :backend backend :rules *panel-rules*))
         (answer (explain program '(fits nav left 150))))
    (ok (typep answer 'why-not))
    (ok (equal (why-not-fact answer) '(fits nav left 150)))
    (ok (null (stand-in-explained backend)))
    (ok (= 1 (length (stand-in-asked-why-not backend))))))

(deftest why-not-is-nil-for-an-atom-that-holds
  (let* ((backend (stand-in))
         (program (query-program :backend backend)))
    (ok (null (why-not program '(fits nav left 250))))
    (ok (null (why-not program '(n 2))))
    (ok (null (stand-in-asked-why-not backend)))))

(deftest why-not-asks-the-backend
  (let* ((backend (stand-in))
         (store (exact-store))
         (program (query-program :backend backend :store store :rules *panel-rules*))
         (answer (why-not program '(fits nav left 150))))
    (ok (typep answer 'why-not))
    (ok (equal (why-not-fact answer) '(fits nav left 150)))
    (ok (equal (mapcar #'reason-kind (why-not-reasons answer)) '(:no-match)))
    (let ((call (first (stand-in-asked-why-not backend))))
      (ok (equal (getf call :atom) '(fits nav left 150)))
      (ok (equal (getf call :rules) (program-rules program)))
      (ok (eq (getf call :store) store))
      (ok (eq (first (getf call :model)) :stand-in-model)))))

(deftest why-not-and-explain-take-ground-atoms
  (let ((program (query-program)))
    (ok (eq :not-ground (syntax-reason (why-not program '(fits nav left ?w)))))
    (ok (eq :not-ground (syntax-reason (explain program '(fits nav left ?w)))))))
