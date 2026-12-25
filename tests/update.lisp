(in-package #:constraint-logic-protocol/tests)

;;; CL1, on the stand-in backends: UPDATE, PROGRAM-DELTA and deltas as data; what a write reads and refuses;
;;; what it hands a backend with and without :incremental, and what it does with the answer.

(defun delta-facts (delta)
  "((added...) (removed...)) of DELTA, each fact as (pattern constraint...)."
  (list (fact-forms (delta-added delta)) (fact-forms (delta-removed delta))))

(defun written (program)
  "What a refused or abandoned write must leave alone: the state of PROGRAM and the delta object."
  (list (program-state program) (program-delta program)))

(defun unchanged-p (program before)
  (let ((now (written program)))
    (and (equal (first now) (first before))
         (eq (second now) (second before)))))

(defun band (relation lower upper &optional (variable '?x))
  "The canonical fact (RELATION v) for LOWER <= v <= UPPER."
  (fact (list relation variable) `(>= ,variable ,lower) `(<= ,variable ,upper)))

;;; Deltas are data

(deftest make-delta-sorts-its-facts
  (let* ((added (list (fact '(q 2)) (fact '(p 1)) (band 'r 0 5) (fact '(q 1))))
         (removed (list (fact '(z 1)) (fact '(a b))))
         (delta (make-delta :added added :removed removed)))
    (ok (typep delta 'delta))
    (ok (equal (delta-facts delta)
               '((((p 1)) ((q 1)) ((q 2)) ((r ?x) (>= ?x 0) (<= ?x 5)))
                 (((a b)) ((z 1))))))
    ;; the lists given are not changed
    (ok (equal (fact-forms added) '(((q 2)) ((p 1)) ((r ?x) (>= ?x 0) (<= ?x 5)) ((q 1)))))
    (ok (equal (fact-forms removed) '(((z 1)) ((a b)))))))

(deftest a-delta-of-nothing
  (let ((delta (make-delta)))
    (ok (null (delta-added delta)))
    (ok (null (delta-removed delta)))
    (ok (eq t (delta-empty-p delta)))))

(deftest delta-empty-p-is-false-for-a-delta-that-adds-or-removes
  (ok (null (delta-empty-p (make-delta :added (list (fact '(p 1)))))))
  (ok (null (delta-empty-p (make-delta :removed (list (fact '(p 1)))))))
  (ok (null (delta-empty-p (make-delta :added (list (fact '(p 1))) :removed (list (fact '(p 2))))))))

(deftest apply-delta-removes-then-adds-and-sorts
  (let* ((facts (list (fact '(p 2)) (band 'r 0 5) (fact '(p 1))))
         ;; the removed fact of r is the same fact under another name
         (delta (make-delta :added (list (fact '(q 9)) (fact '(p 0)))
                            :removed (list (fact '(p 2)) (band 'r 0 5 '?other))))
         (result (apply-delta facts delta)))
    (ok (equal (fact-forms result) '(((p 0)) ((p 1)) ((q 9)))))
    ;; the list given is not changed
    (ok (equal (fact-forms facts) '(((p 2)) ((r ?x) (>= ?x 0) (<= ?x 5)) ((p 1)))))))

(deftest apply-delta-adds-no-fact-twice-and-removes-only-what-is-there
  (let ((facts (list (fact '(p 1)) (band 'r 0 5))))
    (ok (equal (fact-forms (apply-delta facts (make-delta :added (list (fact '(p 1)) (band 'r 0 5 '?y))
                                                          :removed (list (fact '(p 7))))))
               '(((p 1)) ((r ?x) (>= ?x 0) (<= ?x 5)))))
    (ok (equal (fact-forms (apply-delta facts (make-delta))) '(((p 1)) ((r ?x) (>= ?x 0) (<= ?x 5)))))
    (ok (null (apply-delta '() (make-delta))))
    ;; a narrower fact is another fact: it is not removed by the wider one
    (ok (equal (fact-forms (apply-delta facts (make-delta :removed (list (band 'r 0 9)))))
               '(((p 1)) ((r ?x) (>= ?x 0) (<= ?x 5)))))))

(deftest constrained-fact-form-reads-back
  (ok (equal (constrained-fact-form (fact '(p 1))) '(p 1)))
  (ok (equal (constrained-fact-form (fact '(edge a "b" 1/2))) '(edge a "b" 1/2)))
  ;; variables and no constraint: the atom, which :facts reads as every number
  (ok (equal (constrained-fact-form (fact '(any ?z))) '(any ?z)))
  (ok (equal (constrained-fact-form (band 'r 0 5)) '(:constrained (r ?x) (>= ?x 0) (<= ?x 5))))
  (ok (equal (constrained-fact-form (fact '(fits nav left ?w) '(>= ?w 200) '(<= ?w 320)))
             '(:constrained (fits nav left ?w) (>= ?w 200) (<= ?w 320)))))

(deftest delta-form-is-a-plain-list
  (ok (equal (delta-form (make-delta :added (list (band 'r 0 5) (fact '(p 1)))
                                     :removed (list (fact '(q 2)))))
             '(:added ((p 1) (:constrained (r ?x) (>= ?x 0) (<= ?x 5))) :removed ((q 2)))))
  (ok (equal (delta-form (make-delta)) '(:added () :removed ()))))

(defun canonical-of (pattern &rest constraints)
  (multiple-value-bind (fact status) (canonical-fact pattern constraints :store (exact-store))
    (assert (eq status :fact))
    fact))

(defun sample-facts ()
  "Canonical facts of every shape: ground, free, a band, two variables tied, a variable fixed away."
  (list (canonical-of '(p 1))
        (canonical-of '(edge a "b" 1/2))
        (canonical-of '(any ?z))
        (canonical-of '(r ?x) '(>= ?x 0) '(<= ?x 5))
        (canonical-of '(pair ?x ?y) '(>= ?x 0) '(<= ?y 10) '(<= (+ ?x 2) ?y))
        (canonical-of '(half ?x ?y) '(= ?y (* 2 ?x)) '(>= ?x 1) '(<= ?x 3))))

(deftest fact-forms-read-back-through-facts
  (let* ((facts (sample-facts))
         (program (stand-in-program :facts (mapcar #'constrained-fact-form facts))))
    (ok (= 6 (length (program-base-facts program))))
    (ok (same-facts-p (program-base-facts program) facts))
    ;; and the forms of those are the same forms
    (ok (equal (mapcar #'constrained-fact-form (program-base-facts program))
               (mapcar #'constrained-fact-form facts)))))

(deftest a-delta-form-reads-back-through-update
  ;; what one program's write did is replayed on another program from the delta's form alone
  (let* ((facts (sample-facts))
         (source (stand-in-program :facts (list (first facts) (second facts))))
         (replica (stand-in-program :facts (list (first facts) (second facts)))))
    (let ((form (delta-form (update source :assert (cddr facts) :retract (list (first facts))))))
      (ok (= 4 (length (getf form :added))))
      (ok (equal (getf form :removed) '((p 1))))
      (update replica :assert (getf form :added) :retract (getf form :removed))
      (ok (same-facts-p (program-facts replica) (program-facts source)))
      (ok (same-facts-p (program-facts replica) (rest facts))))))

;;; UPDATE: one write

(deftest update-removes-then-adds-in-one-evaluation
  (let* ((backend (stand-in))
         (program (stand-in-program :backend backend :facts '((p 1) (p 2)))))
    (multiple-value-bind (delta complete-p) (update program :assert '((p 3) (q 1)) :retract '((p 1)))
      (ok (= 2 (evaluations backend)))
      ;; the old base facts without the retracted, then the asserted, in order
      (ok (equal (fact-forms (last-evaluation backend :base-facts)) '(((p 2)) ((p 3)) ((q 1)))))
      (ok (equal (fact-forms (program-base-facts program)) '(((p 2)) ((p 3)) ((q 1)))))
      (ok (typep delta 'delta))
      (ok (equal (delta-facts delta) '((((p 3)) ((q 1))) (((p 1))))))
      (ok (eq complete-p t))
      (ok (eq delta (program-delta program))))))

(deftest update-second-value-is-the-programs-completeness
  (let ((program (stand-in-program :backend (stand-in :complete-p nil) :facts '((p 1)))))
    (multiple-value-bind (delta complete-p) (update program :assert '((p 2)))
      (ok (equal (delta-facts delta) '((((p 2))) ())))
      (ok (null complete-p))
      (ok (null (program-complete-p program))))))

(deftest update-takes-every-form-of-a-fact
  (let* ((backend (stand-in))
         (program (stand-in-program :backend backend :facts '((p 1)))))
    (update program :assert (list '(p 2)
                                  '(:constrained (r ?x) (>= ?x 0) (<= ?x 5))
                                  (band 's 1 2)
                                  '(any ?z)))
    (ok (equal (fact-forms (program-base-facts program))
               '(((p 1)) ((p 2)) ((r ?x) (>= ?x 0) (<= ?x 5)) ((s ?x) (>= ?x 1) (<= ?x 2)) ((any ?z)))))
    ;; retracting: the same fact under another name, written another way, as an object, as an atom
    (update program :retract (list '(:constrained (r ?y) (<= (* 2 ?y) 10) (>= ?y 0))
                                   (band 's 1 2 '?other)
                                   '(any ?anything)
                                   '(p 1)))
    (ok (equal (fact-forms (program-base-facts program)) '(((p 2)))))
    (ok (= 3 (evaluations backend)))))

(deftest base-facts-of-an-update-are-kept-in-canonical-form
  (let ((program (stand-in-program)))
    (update program :assert '((:constrained (r ?x ?y) (= ?y (+ ?x 1)) (= ?x 4))
                              (:constrained (s ?x) (>= (* 2 ?x) 3) (>= 10 ?x) (<= ?x 20))))
    (ok (equal (fact-forms (program-base-facts program))
               '(((r 4 5)) ((s ?x) (>= ?x 3/2) (<= ?x 10)))))))

(deftest an-update-of-nothing-changes-nothing
  (let* ((backend (stand-in))
         (program (stand-in-program :backend backend :facts '((p 1))))
         (state (program-state program)))
    (multiple-value-bind (delta complete-p) (update program)
      (ok (eq t (delta-empty-p delta)))
      (ok (eq complete-p t)))
    (ok (eq t (delta-empty-p (update program :assert '() :retract '()))))
    (ok (= 1 (evaluations backend)))
    (ok (equal (program-state program) state))))

(deftest a-fact-in-both-lists-is-a-base-fact-afterwards
  ;; not a base fact before: it is one after
  (let* ((backend (stand-in))
         (program (stand-in-program :backend backend :facts '((p 1)))))
    (ok (equal (delta-facts (update program :assert '((p 2)) :retract '((p 2)))) '((((p 2))) ())))
    (ok (equal (fact-forms (program-base-facts program)) '(((p 1)) ((p 2)))))
    (ok (= 2 (evaluations backend))))
  ;; a base fact before: the base facts do not change, so nothing is evaluated
  (let* ((backend (stand-in))
         (program (stand-in-program :backend backend :facts '((p 1) (p 2) (p 3))))
         (state (program-state program)))
    (ok (eq t (delta-empty-p (update program :assert '((p 2)) :retract '((p 2))))))
    (ok (= 1 (evaluations backend)))
    (ok (equal (program-state program) state))
    ;; with a real change beside it, it stays a base fact
    (update program :assert '((p 1) (p 4)) :retract '((p 1) (p 3)))
    (ok (same-facts-p (program-base-facts program) (mapcar #'fact '((p 1) (p 2) (p 4)))))
    (ok (same-facts-p (last-evaluation backend :base-facts) (mapcar #'fact '((p 1) (p 2) (p 4)))))
    (ok (= 2 (evaluations backend)))))

(deftest-parametrize writes-that-change-no-base-fact ((keys)
                                                      ;; asserting a base fact, also under another name and written another way, and twice; retracting what is
                                                      ;; no base fact: another relation, a narrower fact, a wider fact, a fact that cannot hold (no error)
                                                      :rows '(((:assert ((p 1))))
                                                              ((:assert ((:constrained (r ?y) (<= (* 2 ?y) 10) (>= ?y 0)))))
                                                              ((:assert ((p 1) (p 1) (:constrained (r ?x) (>= ?x 0) (<= ?x 5)))))
                                                              ((:retract ((q 1))))
                                                              ((:retract ((p 7) (:constrained (r ?x) (>= ?x 1) (<= ?x 5)))))
                                                              ((:retract ((:constrained (r ?x) (>= ?x 0) (<= ?x 9)))))
                                                              ((:retract ((:constrained (p ?x) (>= ?x 3) (<= ?x 2)))))
                                                              ((:assert ((p 1)) :retract ((q 1)) :budget 3))))
    (let* ((backend (stand-in))
         (program (stand-in-program :backend backend
                                    :facts '((p 1) (:constrained (r ?x) (>= ?x 0) (<= ?x 5)))))
         (state (program-state program)))
    (multiple-value-bind (delta complete-p) (apply #'update program keys)
      (ok (eq t (delta-empty-p delta)))
      (ok (eq complete-p t))
      (ok (eq delta (program-delta program))))
    ;; the backend is not called and the program is as it was
    (ok (= 1 (evaluations backend)))
    (ok (equal (program-state program) state))))

(deftest a-write-that-changes-nothing-leaves-steps-and-completeness
  (let* ((backend (stand-in :complete-p nil :steps 7))
         (program (stand-in-program :backend backend :facts '((p 1)))))
    (multiple-value-bind (delta complete-p) (update program :assert '((p 1)))
      (ok (eq t (delta-empty-p delta)))
      (ok (null complete-p)))
    (ok (eql (program-steps program) 7))
    (ok (null (program-complete-p program)))
    (ok (= 1 (evaluations backend)))))

(deftest duplicates-in-one-update-are-one-fact
  (let* ((backend (stand-in))
         (program (stand-in-program :backend backend)))
    (update program :assert '((p 9) (p 9) (:constrained (r ?x) (>= ?x 0)) (:constrained (r ?y) (>= ?y 0))))
    (ok (equal (fact-forms (program-base-facts program)) '(((p 9)) ((r ?x) (>= ?x 0)))))))

(deftest the-budget-of-an-update
  (let* ((backend (stand-in))
         (program (stand-in-program :backend backend :rules (list *counting-rule*) :facts '((n 0)) :budget 5)))
    (update program :assert '((n 100)) :budget 3)
    (ok (eql (last-evaluation backend :budget) 3))
    (let ((*constraint-logic-budget* 11))
      (update program :retract '((n 100))))
    (ok (eql (last-evaluation backend :budget) 11))
    (ok (equal (last-evaluation backend :budgeted) '(n)))))

;;; UPDATE: what is refused, with which form, and that nothing changed

(deftest-parametrize update-refuses-what-facts-refuse ((keys kind reason form)
                                                       ;; the form is the element as it was given, also after good elements and beside good retractions; what is
                                                       ;; retracted is read and checked too; a list of facts that is no proper list is itself the form
                                                       :rows '(((:assert ((m (f 1)))) :syntax :malformed (m (f 1)))
                                                               ((:assert (7)) :syntax :malformed 7)
                                                               ((:assert ((:constrained))) :syntax :malformed (:constrained))
                                                               ((:assert ((:where 1))) :syntax :malformed (:where 1))
                                                               ((:assert ((:constrained (m ?x) (foo ?x)))) :syntax :malformed (:constrained (m ?x) (foo ?x)))
                                                               ((:assert ((:constrained (m ?x) (>= (* ?x ?x) 1)))) :syntax :non-linear (>= (* ?x ?x) 1))
                                                               ((:assert ((:constrained (m ?x) (< ?x 3)))) :unsupported :strict-inequality (< ?x 3))
                                                               ((:assert ((:constrained (m ?x) (>= ?x 3) (<= ?x 2)))) :syntax :infeasible-fact
                                                                (:constrained (m ?x) (>= ?x 3) (<= ?x 2)))
                                                               ((:assert ((p 5) (p 6) (m (f 1))) :retract ((p 1))) :syntax :malformed (m (f 1)))
                                                               ((:retract ((m (f 1)))) :syntax :malformed (m (f 1)))
                                                               ((:retract ((p 1) (:constrained (m ?x) (< ?x 3)))) :unsupported :strict-inequality (< ?x 3))
                                                               ((:assert ((p 5)) :retract ((:constrained))) :syntax :malformed (:constrained))
                                                               ((:assert (p 5)) :syntax :malformed p)
                                                               ((:assert ((p 5) . 6)) :syntax :malformed ((p 5) . 6))
                                                               ((:retract 5) :syntax :malformed 5)))
    (let* ((backend (stand-in))
         (program (stand-in-program :backend backend :facts '((p 1) (p 2))))
         (before (written program)))
    (multiple-value-bind (signalled-reason signalled-form)
        (ecase kind
          (:syntax (call-for-syntax-reason (lambda () (apply #'update program keys))))
          (:unsupported (call-for-unsupported-feature (lambda () (apply #'update program keys)))))
      (ok (eq signalled-reason reason))
      (ok (equal signalled-form form)))
    (ok (unchanged-p program before))
    (ok (= 1 (evaluations backend)))))

(deftest the-whole-program-is-checked-on-an-update
  (let* ((backend (stand-in))
         (program (stand-in-program :backend backend
                                    :rules '((rule (q ?x) :- (m ?x) (not (p ?x))))
                                    :facts '((m 1) (p 1))))
         (before (written program)))
    ;; a fact that opens position 0 of m makes the rule's negation one of a constraint variable
    (multiple-value-bind (feature form)
        (unsupported-feature (update program :assert '((m 2) (:constrained (m ?v) (>= ?v 0)))))
      (ok (eq feature :constraint-negation))
      (ok (equal form '(not (p ?x)))))
    (ok (unchanged-p program before))
    (ok (= 1 (evaluations backend)))
    (update program :assert '((m 2)))
    (ok (= 2 (evaluations backend)))))

(deftest termination-static-holds-for-an-update
  (let* ((backend (stand-in))
         (program (stand-in-program :backend backend :rules *closure-rules* :facts '((edge 1 2))
                                    :termination :static))
         (before (written program)))
    (ok (signals (update program :assert '((edge 2 3) (:constrained (edge ?x 5) (>= ?x 0))))
                 'constraint-logic-unbounded-recursion))
    (ok (unchanged-p program before))
    (ok (= 1 (evaluations backend)))
    (handler-bind ((constraint-logic-unbounded-recursion
                     (lambda (c) (invoke-restart (find-restart 'continue c)))))
      (update program :assert '((edge 2 3) (:constrained (edge ?x 5) (>= ?x 0)))))
    (ok (= 2 (evaluations backend)))
    (ok (equal (last-evaluation backend :budgeted) '(path)))
    (ok (equal (multiple-value-list (program-termination program)) '(:budget (path))))
    (ok (= 3 (length (program-base-facts program))))))

(deftest an-update-with-an-undecided-base-fact-signals-and-changes-nothing
  (let* ((store (make-counting-store))
         (backend (stand-in))
         (program (stand-in-program :backend backend :store store
                                    :facts '((m 1) (:constrained (v ?x) (>= ?x 0)))))
         (before (written program)))
    (setf (counting-store-budget store) 0)
    ;; the form is the element as it was given, beside elements that need no store
    (let ((c (undecided-condition
              (lambda () (update program :assert '((m 5) (:constrained (w ?x) (>= ?x 0))))))))
      (ok (typep c 'constraint-logic-undecided))
      (ok (equal (constraint-logic-undecided-form c) '(:constrained (w ?x) (>= ?x 0))))
      (ok (eql (constraint-logic-undecided-budget c) 0)))
    (let ((c (undecided-condition
              (lambda () (update program :retract '((m 1) (:constrained (v ?x) (>= ?x 0))))))))
      (ok (typep c 'constraint-logic-undecided))
      (ok (equal (constraint-logic-undecided-form c) '(:constrained (v ?x) (>= ?x 0)))))
    (ok (unchanged-p program before))
    (ok (= 1 (evaluations backend)))
    ;; the :store condition comes first, and STORE-VALUE on it resumes the write
    (multiple-value-bind (values signals)
        (call-recording-budgets
         (lambda () (update program :assert '((m 5) (:constrained (w ?x) (>= ?x 0))))) 1000)
      (ok (typep (first values) 'delta))
      (ok (only-store-signals-p signals 0)))
    (ok (= 2 (evaluations backend)))
    (ok (equal (fact-forms (program-base-facts program))
               '(((m 1)) ((v ?x) (>= ?x 0)) ((m 5)) ((w ?x) (>= ?x 0)))))))

;;; ASSERT-FACT and RETRACT-FACT are an UPDATE of one fact; PROGRAM-DELTA

(deftest the-delta-of-make-program-is-the-whole-model
  (let* ((program (stand-in-program :backend (stand-in :extra (list (band 'r 0 5)))
                                    :facts '((p 2) (p 1))))
         (delta (program-delta program)))
    (ok (typep delta 'delta))
    (ok (equal (delta-facts delta) '((((p 1)) ((p 2)) ((r ?x) (>= ?x 0) (<= ?x 5))) ())))
    (ok (same-facts-p (delta-added delta) (program-facts program))))
  (ok (eq t (delta-empty-p (program-delta (stand-in-program))))))

(deftest assert-fact-and-retract-fact-leave-their-delta
  (let* ((backend (stand-in))
         (program (stand-in-program :backend backend :facts '((p 1)))))
    (ok (eq (assert-fact program '(r ?x) :where '((>= ?x 0) (<= ?x 5))) program))
    (ok (equal (delta-facts (program-delta program)) '((((r ?x) (>= ?x 0) (<= ?x 5))) ())))
    (ok (eq (retract-fact program '(p 1)) program))
    (ok (equal (delta-facts (program-delta program)) '(() (((p 1))))))
    (ok (= 3 (evaluations backend)))
    ;; a write of one fact that changes nothing has an empty delta
    (assert-fact program '(r ?y) :where '((<= ?y 5) (>= ?y 0)))
    (ok (eq t (delta-empty-p (program-delta program))))
    (retract-fact program '(p 1))
    (ok (eq t (delta-empty-p (program-delta program))))
    (ok (= 3 (evaluations backend)))))

(deftest the-conditions-of-assert-fact-keep-their-forms
  ;; as in 0.1.1: the atom, not an element; only UPDATE carries the element
  (let* ((program (stand-in-program :facts '((p 1))))
         (before (written program)))
    (multiple-value-bind (reason form)
        (syntax-reason (assert-fact program '(m ?x) :where '((>= ?x 3) (<= ?x 2))))
      (ok (eq reason :infeasible-fact))
      (ok (equal form '(m ?x))))
    (ok (unchanged-p program before))))

(deftest program-delta-is-of-the-last-write-that-returned
  (let* ((fail nil)
         (backend (stand-in :on-evaluate (lambda () (when fail (error "stand-in: evaluation failed")))))
         (program (stand-in-program :backend backend :facts '((p 1)))))
    (update program :assert '((p 2)))
    (let ((delta (program-delta program)))
      (ok (equal (delta-facts delta) '((((p 2))) ())))
      (ok (eq delta (program-delta program)))
      ;; a refused write and a write the backend fails leave it
      (ok (eq :malformed (syntax-reason (update program :assert '((m (f 1)))))))
      (ok (eq delta (program-delta program)))
      (setf fail t)
      (ok (signals (update program :assert '((p 3))) 'simple-error))
      (ok (eq delta (program-delta program)))
      (setf fail nil)
      (update program :retract '((p 1)))
      (ok (equal (delta-facts (program-delta program)) '(() (((p 1)))))))))

;;; The delta is the difference of the two models

(defun scripted-program (backend models &rest keys)
  "A program on BACKEND, a scripted stand-in, whose successive models have the facts MODELS."
  (setf (stand-in-script backend) (copy-list models))
  (apply #'stand-in-program :backend backend keys))

(deftest-parametrize the-delta-is-the-difference-of-the-two-models ((incremental complete-p)
                                                                    :rows '((nil t) (nil nil) (t t)))
    ;; whatever the backend: evaluated from nothing, stopped at a budget, or incremental with no delta of its own
  (let* ((backend (scripted-stand-in :incremental incremental :complete-p complete-p))
         (before (list (fact '(p 1)) (band 'r 0 5) (band 's 0 5) (band 'u 2 3) (fact '(k 1))))
         ;; r renamed, s widened, u narrowed, (k 1) kept, (p 1) gone, (p 2) and (q a) new
         (after (list (fact '(q a)) (band 's 0 9 '?y) (fact '(k 1)) (band 'u 2 5/2) (band 'r 0 5 '?z)
                      (fact '(p 2))))
         (program (scripted-program backend (list before after) :facts '((base 1)))))
    (multiple-value-bind (delta now-complete-p) (update program :assert '((base 2)))
      (ok (eq now-complete-p complete-p))
      (ok (equal (delta-facts delta)
                 '((((p 2)) ((q a)) ((s ?y) (>= ?y 0) (<= ?y 9)) ((u ?x) (>= ?x 2) (<= ?x 5/2)))
                   (((p 1)) ((s ?x) (>= ?x 0) (<= ?x 5)) ((u ?x) (>= ?x 2) (<= ?x 3))))))
      ;; applying it to the facts before gives the facts after
      (ok (same-facts-p (apply-delta before delta) after))
      (ok (same-facts-p (apply-delta before delta) (program-facts program))))))

(deftest a-write-that-changes-no-fact-of-the-model-has-an-empty-delta
  ;; the base facts change, the model does not
  (let* ((backend (scripted-stand-in))
         (model (list (fact '(p 1)) (band 'r 0 5)))
         (program (scripted-program backend (list model (list (band 'r 0 5 '?other) (fact '(p 1))))
                                    :facts '((base 1)))))
    (ok (eq t (delta-empty-p (update program :assert '((base 2))))))
    (ok (= 2 (evaluations backend)))))

;;; A backend without :incremental is given the whole program

(deftest a-backend-without-incremental-evaluates-from-nothing
  (let* ((backend (scripted-stand-in))
         (program (stand-in-program :backend backend :rules *closure-rules* :facts '((edge 1 2)))))
    (update program :assert '((edge 2 3)) :retract '((edge 1 2)) :budget 4)
    (ok (= 2 (evaluations backend)))
    (ok (zerop (updates backend)))
    (ok (every #'eq (last-evaluation backend :rules) (program-rules program)))
    (ok (equal (fact-forms (last-evaluation backend :base-facts)) '(((edge 2 3)))))
    (ok (eq (last-evaluation backend :store) (program-store program)))
    (ok (eql (last-evaluation backend :budget) 4))
    (assert-fact program '(edge 3 4))
    (retract-fact program '(edge 2 3))
    (ok (= 4 (evaluations backend)))
    (ok (zerop (updates backend)))))

;;; A backend with :incremental is given the change

(deftest an-incremental-backend-is-given-the-update
  (let* ((backend (scripted-stand-in :incremental t))
         (program (stand-in-program :backend backend :rules (list *counting-rule*)
                                    :facts '((n 1) (n 2)))))
    ;; MAKE-PROGRAM evaluates from nothing
    (ok (= 1 (evaluations backend)))
    (ok (zerop (updates backend)))
    (let ((first-model (first (stand-in-returned backend))))
      (update program :assert '((n 3) (n 1)) :retract '((n 2) (zz 1)) :budget 4)
      (ok (= 1 (evaluations backend)))
      (ok (= 1 (updates backend)))
      ;; the model of the last write, itself
      (ok (eq (last-update backend :model) first-model))
      (ok (= 1 (length (last-update backend :rules))))
      (ok (every #'eq (last-update backend :rules) (program-rules program)))
      ;; the new base facts, canonical
      (ok (equal (fact-forms (last-update backend :base-facts)) '(((n 1)) ((n 3)))))
      (ok (eq (last-update backend :store) (program-store program)))
      ;; what was added to and removed from the base facts, and nothing else
      (ok (equal (fact-forms (last-update backend :asserted)) '(((n 3)))))
      (ok (equal (fact-forms (last-update backend :retracted)) '(((n 2)))))
      (ok (eql (last-update backend :budget) 4))
      (ok (equal (last-update backend :budgeted) '(n))))
    ;; the next write is given the model that update returned
    (let ((second-model (first (stand-in-returned backend)))
          (*constraint-logic-budget* 13))
      (assert-fact program '(n ?x) :where '((>= ?x 7) (<= ?x 8)))
      (ok (= 2 (updates backend)))
      (ok (eq (last-update backend :model) second-model))
      (ok (equal (fact-forms (last-update backend :asserted)) '(((n ?x) (>= ?x 7) (<= ?x 8)))))
      (ok (null (last-update backend :retracted)))
      (ok (eql (last-update backend :budget) 13))
      (retract-fact program '(n 1))
      (ok (= 3 (updates backend)))
      (ok (null (last-update backend :asserted)))
      (ok (equal (fact-forms (last-update backend :retracted)) '(((n 1)))))
      (ok (= 1 (evaluations backend))))))

(deftest the-model-of-an-incremental-backend-is-the-programs
  (let* ((backend (scripted-stand-in :incremental t :extra (list (band 'r 0 5))))
         (program (stand-in-program :backend backend :facts '((p 1)))))
    (setf (stand-in-completeness backend) nil
          (stand-in-step-count backend) 3)
    (multiple-value-bind (delta complete-p) (update program :assert '((p 2)))
      (ok (equal (delta-facts delta) '((((p 2))) ())))
      (ok (null complete-p)))
    (ok (equal (fact-forms (program-facts program)) '(((p 1)) ((p 2)) ((r ?x) (>= ?x 0) (<= ?x 5)))))
    (ok (null (program-complete-p program)))
    (ok (eql (program-steps program) 3))
    (ok (eq t (holds-p program '(p 2))))))

(deftest the-delta-an-incremental-backend-returns-is-the-programs
  (let* ((canned (make-delta :added (list (fact '(canned 1))) :removed (list (fact '(canned 2)))))
         (backend (scripted-stand-in :incremental t
                                     :delta (lambda (old new) (declare (ignore old new)) canned)))
         (program (stand-in-program :backend backend :facts '((p 1)))))
    ;; it is not computed again
    (ok (equal (delta-facts (update program :assert '((p 2)))) '((((canned 1))) (((canned 2))))))
    (ok (equal (delta-facts (program-delta program)) '((((canned 1))) (((canned 2))))))))

(deftest an-incremental-backend-that-returns-no-delta-gets-the-difference
  (let* ((backend (scripted-stand-in :incremental t))
         (program (stand-in-program :backend backend :facts '((p 1) (p 2)))))
    (ok (equal (delta-facts (update program :assert '((p 3)) :retract '((p 1)))) '((((p 3))) (((p 1))))))
    (ok (= 1 (updates backend)))))

(deftest a-program-that-is-not-complete-is-evaluated-from-nothing
  (let* ((backend (scripted-stand-in :incremental t :complete-p nil))
         (program (stand-in-program :backend backend :facts '((p 1)))))
    (ok (null (program-complete-p program)))
    ;; the model of a stopped write is no ground for an update
    (setf (stand-in-completeness backend) t)
    (ok (equal (delta-facts (update program :assert '((p 2)))) '((((p 2))) ())))
    (ok (= 2 (evaluations backend)))
    (ok (zerop (updates backend)))
    (ok (equal (fact-forms (last-evaluation backend :base-facts)) '(((p 1)) ((p 2)))))
    (ok (eq t (program-complete-p program)))
    ;; that write was complete: the next one is an update
    (setf (stand-in-completeness backend) nil)
    (update program :assert '((p 3)))
    (ok (= 2 (evaluations backend)))
    (ok (= 1 (updates backend)))
    (ok (null (program-complete-p program)))
    ;; and the one after it is evaluated from nothing again
    (update program :retract '((p 1)))
    (ok (= 3 (evaluations backend)))
    (ok (= 1 (updates backend)))))

(deftest a-write-that-changes-nothing-does-not-reach-an-incremental-backend
  (let* ((backend (scripted-stand-in :incremental t))
         (program (stand-in-program :backend backend :facts '((p 1)))))
    (ok (eq t (delta-empty-p (update program :assert '((p 1)) :retract '((q 1))))))
    (assert-fact program '(p 1))
    (retract-fact program '(q 1))
    (ok (zerop (updates backend)))
    (ok (= 1 (evaluations backend)))))

(deftest the-checks-come-before-an-incremental-backend
  (let* ((backend (scripted-stand-in :incremental t))
         (program (stand-in-program :backend backend
                                    :rules '((rule (q ?x) :- (m ?x) (not (p ?x))))
                                    :facts '((m 1) (p 1))))
         (before (written program)))
    (ok (eq :infeasible-fact
            (syntax-reason (update program :assert '((:constrained (m ?x) (>= ?x 3) (<= ?x 2)))))))
    (ok (eq :constraint-negation
            (unsupported-feature (update program :assert '((:constrained (m ?v) (>= ?v 0)))))))
    (ok (unchanged-p program before))
    (ok (zerop (updates backend)))))

(deftest an-incremental-backend-is-told-the-budgeted-relations-of-the-new-program
  (let* ((backend (scripted-stand-in :incremental t))
         (program (stand-in-program :backend backend :rules *closure-rules* :facts '((edge 1 2)))))
    (ok (equal (multiple-value-list (program-termination program)) '(:static ())))
    (update program :assert '((edge 2 3)))
    (ok (null (last-update backend :budgeted)))
    ;; a fact with a variable opens position 0 of edge, and with it the recursive path
    (update program :assert '((:constrained (edge ?x 5) (>= ?x 0))))
    (ok (equal (last-update backend :budgeted) '(path)))
    (ok (equal (multiple-value-list (program-termination program)) '(:budget (path))))
    (update program :retract '((:constrained (edge ?x 5) (>= ?x 0))))
    (ok (null (last-update backend :budgeted)))
    (ok (equal (multiple-value-list (program-termination program)) '(:static ())))))

;;; Writes are atomic: an error or a non-local exit leaves the program as it was

(deftest-parametrize an-error-of-the-backend-leaves-the-program-as-it-was ((incremental) :rows '((nil) (t)))
    (let* ((fail nil)
         (hook (lambda () (when fail (error "stand-in: write failed"))))
         (backend (scripted-stand-in :incremental incremental :on-evaluate hook :on-update hook))
         (program (stand-in-program :backend backend :facts '((p 1))))
         (before (written program)))
    (setf fail t)
    (ok (signals (update program :assert '((p 2)) :retract '((p 1))) 'simple-error))
    (ok (unchanged-p program before))
    (ok (signals (assert-fact program '(p 2)) 'simple-error))
    (ok (signals (retract-fact program '(p 1)) 'simple-error))
    (ok (unchanged-p program before))
    (setf fail nil)
    (ok (equal (delta-facts (update program :assert '((p 2)) :retract '((p 1)))) '((((p 2))) (((p 1))))))
    (ok (eq t (holds-p program '(p 2))))
    (ok (null (holds-p program '(p 1))))))

(deftest-parametrize a-write-left-by-a-non-local-exit-leaves-the-program-as-it-was ((incremental) :rows '((nil) (t)))
    ;; the backend signals a budget condition and a handler leaves the write
  (let* ((signalling nil)
         (hook (lambda () (when signalling (setf *sink* (signal-budget-exceeded :steps 1)))))
         (backend (scripted-stand-in :incremental incremental :on-evaluate hook :on-update hook))
         (program (stand-in-program :backend backend :facts '((p 1))))
         (before (written program)))
    (setf signalling t)
    (ok (eq :left (block write
                    (handler-bind ((constraint-logic-budget-exceeded
                                     (lambda (c) (declare (ignore c)) (return-from write :left))))
                      (update program :assert '((p 2)) :retract '((p 1)))))))
    (ok (unchanged-p program before))
    (ok (eq :left (catch 'out
                    (handler-bind ((constraint-logic-budget-exceeded
                                     (lambda (c) (declare (ignore c)) (throw 'out :left))))
                      (assert-fact program '(p 2))))))
    (ok (unchanged-p program before))
    (ok (eq t (holds-p program '(p 1))))
    (ok (null (holds-p program '(p 2))))
    ;; the program still takes writes
    (setf signalling nil)
    (ok (equal (delta-facts (update program :assert '((p 2)) :retract '((p 1)))) '((((p 2))) (((p 1))))))
    (ok (equal (fact-forms (program-facts program)) '(((p 2)))))))
