(in-package #:constraint-logic-protocol/conformance)

;;; CL1: writes. After every write the program is compared with an oracle: MAKE-PROGRAM from nothing on the
;;; same rules and the same base facts, on the backend under test. The laws are those of the section "CL1
;;; contract" of the brief; a backend with and without :incremental must keep them all.

(defun incremental-p ()
  "True when the backend under test lists :incremental."
  (and (member :incremental (backend-capabilities *backend*)) t))

(defun base-fact (form)
  "The canonical fact of FORM, an atom or (:constrained ATOM constraint...), computed by the suite."
  (multiple-value-bind (pattern constraints)
      (if (eq (first form) :constrained)
          (values (second form) (cddr form))
          (values form '()))
    (multiple-value-bind (fact status) (canonical-fact pattern constraints :store (exact-store))
      (assert (eq status :fact))
      fact)))

(defun written-base (base asserts retracts)
  "BASE, a list of canonical facts, after one write: without RETRACTS, then with ASSERTS, each once."
  (let ((new (remove-if (lambda (f) (member f retracts :test #'constrained-fact=)) base)))
    (dolist (f asserts new)
      (unless (member f new :test #'constrained-fact=)
        (setf new (append new (list f)))))))

(defun facts-minus (facts others)
  "The facts of FACTS that no fact of OTHERS is CONSTRAINED-FACT= to."
  (remove-if (lambda (f) (member f others :test #'constrained-fact=)) facts))

(defun delta-law-p (before after delta)
  "DELTA is the difference of the facts BEFORE and AFTER a write: what is new, what is gone, each sorted, and
applying it to BEFORE gives AFTER."
  (and (typep delta 'delta)
       (same-facts-p (delta-added delta) (facts-minus after before))
       (same-facts-p (delta-removed delta) (facts-minus before after))
       (sorted-p (delta-added delta))
       (sorted-p (delta-removed delta))
       (let ((applied (apply-delta before delta)))
         (and (same-facts-p applied after) (sorted-p applied)))))

(defun decided-holds-p (program atom)
  (multiple-value-bind (holds decided) (holds-p program atom)
    (assert decided)
    (and holds t)))

(defun probe-points (fact)
  "Ground atoms to ask about FACT: one of its own, and for a fact of one variable the points at its bounds and
just outside them."
  (multiple-value-bind (sample status) (fact-sample fact :store (exact-store))
    (assert (eq status :sample))
    (cons sample
          (let ((variables (constrained-fact-variables fact)))
            (when (= 1 (length variables))
              (multiple-value-bind (lower upper) (fact-bounds fact (first variables) :store (exact-store))
                (loop for value in (append (when lower (list (- lower 1) lower))
                                           (when upper (list upper (+ upper 1))))
                      collect (subst value (first variables) (constrained-fact-pattern fact)))))))))

(defun relations-of (facts)
  (remove-duplicates (mapcar (lambda (f) (first (constrained-fact-pattern f))) facts)))

(defun whole-relation (program relation)
  "The answers to the query for every fact of RELATION, whose arity is that of a fact of PROGRAM or 1."
  (let* ((fact (find relation (program-facts program)
                     :key (lambda (f) (first (constrained-fact-pattern f)))))
         (arity (if fact (length (rest (constrained-fact-pattern fact))) 1)))
    (query program (cons relation (loop for i from 1 to arity
                                        collect (intern (format nil "?Q~D" i)))))))

(defun write-defects (program oracle before delta)
  "The laws of a write that PROGRAM breaks, as keywords; NIL when it keeps them all. ORACLE is the program made
from nothing on the same rules and base facts, BEFORE the facts of PROGRAM before the write, DELTA the delta of
the write."
  (let* ((after (program-facts program))
         (expected (program-facts oracle))
         (points (remove-duplicates (loop for f in (append expected after before) append (probe-points f))
                                    :test #'equal))
         (defects '()))
    (flet ((law (name holds) (unless holds (push name defects))))
      (law :base-facts (same-facts-p (program-base-facts program) (program-base-facts oracle)))
      ;; the model is the model from nothing
      (law :model (same-facts-p after expected))
      (law :complete (and (eq (program-complete-p program) t) (eq (program-complete-p oracle) t)))
      (law :sorted (sorted-p after))
      (law :covering (no-fact-covers-another-p program))
      ;; the delta is the difference of the two models, and it is the program's
      (law :delta (delta-law-p before after delta))
      (law :program-delta (eq delta (program-delta program)))
      ;; every proof replays, every premise is covered by the model, every leaf is a base fact
      (law :proofs (every-fact-has-a-proof-p program))
      (law :holds (every (lambda (point) (eq (decided-holds-p program point) (decided-holds-p oracle point)))
                         points))
      (law :why-not (every (lambda (point) (equal (reasons program point) (reasons oracle point))) points))
      (law :query (every (lambda (relation)
                           (same-facts-p (whole-relation program relation) (whole-relation oracle relation)))
                         (relations-of (append expected after before)))))
    (nreverse defects)))

(defun call-answering-budgets (thunk)
  "Call THUNK with every budget signal answered by a large allowance."
  (handler-bind ((constraint-logic-budget-exceeded (lambda (c) (store-value 100000 c))))
    (funcall thunk)))

(defun split-fact-form (form)
  "The atom and the constraints of FORM, as ASSERT-FACT and RETRACT-FACT take them."
  (if (eq (first form) :constrained)
      (values (second form) (cddr form))
      (values form '())))

(defun plain (tree)
  "TREE with every constrained fact in it replaced by its form, so that EQUAL compares it."
  (cond ((typep tree 'constrained-fact) (fact-form tree))
        ((consp tree) (cons (plain (car tree)) (plain (cdr tree))))
        (t tree)))

(defun model-answers (model rules atoms)
  "What MODEL, a model of the backend under test, answers, as lists: its facts with the proof of each, the
facts of each relation, and for each of the ground ATOMS the why-not of the backend."
  (list (model-summary model)
        (mapcar (lambda (relation) (fact-forms (backend-facts *backend* model :relation relation)))
                (relations-of (backend-facts *backend* model)))
        (mapcar (lambda (atom)
                  (multiple-value-bind (why decided-p) (backend-why-not *backend* model rules atom (exact-store))
                    (list atom decided-p
                          (and why
                               (plain (mapcar (lambda (reason)
                                                (list (rule-form (reason-rule reason)) (reason-kind reason)
                                                      (reason-literal reason) (reason-index reason)
                                                      (reason-core reason)))
                                              (why-not-reasons why)))))))
                atoms)))

(defun program-answers (program atoms)
  "What PROGRAM answers, as lists, with every budget signal answered: its state, its facts with the proof of
each, HOLDS-P and the reasons of WHY-NOT for each of the ground ATOMS, and the query for every relation."
  (call-answering-budgets
   (lambda ()
     (list (program-state program)
           (fact-forms (program-facts program))
           (mapcar (lambda (f) (proof-summary (explain program f))) (program-facts program))
           (mapcar (lambda (atom) (list atom (holds-p program atom) (reasons program atom))) atoms)
           (mapcar (lambda (relation) (fact-forms (whole-relation program relation)))
                   (relations-of (program-facts program)))))))

(defun leaving-after (n thunk)
  "Call THUNK with the first N budget signals answered by a large allowance and the next one leaving it by a
non-local exit. Values: those of THUNK, or NIL and :left."
  (let ((count 0))
    (block leaving
      (handler-bind ((constraint-logic-budget-exceeded
                       (lambda (c)
                         (cond ((< count n) (incf count) (store-value 100000 c))
                               (t (return-from leaving (values nil :left)))))))
        (funcall thunk)))))

(defun budgeted-relations (rules base)
  (nth-value 1 (check-termination rules :facts base)))

(defun backend-write-defects (rules old-base asserts retracts &key (budget 300) leave-after)
  "What a write does to the model it starts from, on a backend that lists :incremental (NIL for another).
RULES are checked rules, OLD-BASE the canonical base facts before, ASSERTS and RETRACTS the canonical facts of
the write. OLD-BASE is evaluated from nothing, the write is handed to BACKEND-UPDATE with that model, and the
laws broken are returned: :model-before when the model before answers differently afterwards (facts, proofs,
relations, why-nots), :model-after when a complete update differs from the evaluation from nothing, :again
when the model before is no ground for the same write a second time. LEAVE-AFTER, a number n: the first n
budget signals of the update are answered and the next one leaves it; NIL: every signal is declined."
  (when (incremental-p)
    (let* ((new-base (written-base old-base asserts retracts))
           (asserted (facts-minus new-base old-base))
           (retracted (facts-minus old-base new-base))
           (store (exact-store))
           (defects '()))
      (when (or asserted retracted)
        (multiple-value-bind (model old-complete-p)
            (call-answering-budgets
             (lambda () (backend-evaluate *backend* rules old-base store :budget budget
                                                                         :budgeted (budgeted-relations rules old-base))))
          (when (eq old-complete-p t)
            (let* ((atoms (remove-duplicates
                           (loop for f in (append (backend-facts *backend* model) asserted retracted)
                                 append (probe-points f))
                           :test #'equal))
                   (answers (model-answers model rules atoms))
                   (budgeted (budgeted-relations rules new-base))
                   (expected (backend-facts *backend*
                                            (call-answering-budgets
                                             (lambda () (backend-evaluate *backend* rules new-base store
                                                                          :budget budget :budgeted budgeted))))))
              (flet ((write-it ()
                       (backend-update *backend* model rules new-base store
                                       :asserted asserted :retracted retracted
                                       :budget budget :budgeted budgeted)))
                (multiple-value-bind (new-model complete-p)
                    (if leave-after (leaving-after leave-after #'write-it) (write-it))
                  (unless (equal (model-answers model rules atoms) answers)
                    (push :model-before defects))
                  (when (and (eq complete-p t)
                             (not (same-facts-p (backend-facts *backend* new-model) expected)))
                    (push :model-after defects)))
                (multiple-value-bind (again complete-p) (call-answering-budgets #'write-it)
                  (unless (and (eq complete-p t) (same-facts-p (backend-facts *backend* again) expected))
                    (push :again defects))
                  (unless (equal (model-answers model rules atoms) answers)
                    (pushnew :model-before defects))))))))
      (nreverse defects))))

(defun left-write-defects (rules base asserts retracts &key (budget 300) (leave-after '(0 1 3)))
  "A write that is left, through the protocol. For each number n of LEAVE-AFTER: the program of RULES and the
facts BASE is made on a store that leaves every question open (its signals answered), then the write of
ASSERTS and RETRACTS is applied with the first n budget signals answered and the next one leaving it by a
non-local exit. Values: the n for which the write was left and the program then answers differently than
before (state, facts, proofs, HOLDS-P, why-nots, queries); the n for which the write was left at all."
  (let ((defects '()) (left '()))
    (dolist (n leave-after (values (nreverse defects) (nreverse left)))
      (let* ((victim (call-answering-budgets
                      (lambda () (program :rules rules :facts base :budget budget :store (exact-store 0)))))
             (atoms (remove-duplicates (loop for f in (program-facts victim) append (probe-points f))
                                       :test #'equal))
             (answers (program-answers victim atoms))
             (delta (program-delta victim)))
        (when (eq :left (nth-value 1 (leaving-after n (lambda ()
                                                        (update victim :assert asserts :retract retracts
                                                                       :budget budget)))))
          (push n left)
          (unless (and (equal (program-answers victim atoms) answers)
                       (eq (program-delta victim) delta))
            (push n defects)))))))

(defun run-writes (rules initial writes &key (budget 300) store-budget)
  "Make the program of RULES and the fact forms INITIAL on the backend under test and apply WRITES in order,
each (:assert FORM), through ASSERT-FACT, (:retract FORM), through RETRACT-FACT, or (:update ASSERTS RETRACTS).
After MAKE-PROGRAM and after every write the program is held against the oracle. Before every write the state
before it is held against itself: the model handed to BACKEND-UPDATE (BACKEND-WRITE-DEFECTS) and, for every
third write, a program that the write is left from (LEFT-WRITE-DEFECTS). With STORE-BUDGET the program asks a
store of that budget and every budget signal is answered, and the state before is not looked at. Returns
((index . defects) ...) for the writes that broke a law, NIL when none did; the index of MAKE-PROGRAM is
:make."
  (flet ((run ()
           (let* ((base (written-base '() (mapcar #'base-fact initial) '()))
                  (program (if store-budget
                               (program :rules rules :facts initial :budget budget
                                        :store (exact-store store-budget))
                               (program :rules rules :facts initial :budget budget)))
                  (report '()))
             (flet ((check (index delta before)
                      (let ((defects (write-defects program
                                                    (program :rules rules :facts base :budget budget)
                                                    before delta)))
                        (when defects (push (cons index defects) report))))
                    (check-before (index asserts retracts)
                      (unless store-budget
                        (let ((defects (append (backend-write-defects (program-rules program) base
                                                                      (mapcar #'base-fact asserts)
                                                                      (mapcar #'base-fact retracts)
                                                                      :budget budget
                                                                      :leave-after (and (oddp index) (floor index 2)))
                                               (when (= 1 (mod index 3))
                                                 (and (left-write-defects rules base asserts retracts
                                                                          :budget budget :leave-after '(1 4))
                                                      (list :left))))))
                          (when defects (push (cons index defects) report))))))
               (check :make (program-delta program) '())
               (loop for (kind . arguments) in writes
                     for index from 0
                     do (let ((before (program-facts program)))
                          (ecase kind
                            (:update
                             (destructuring-bind (asserts retracts) arguments
                               (check-before index asserts retracts)
                               (setf base (written-base base
                                                        (mapcar #'base-fact asserts)
                                                        (mapcar #'base-fact retracts)))
                               (check index
                                      (update program :assert asserts :retract retracts :budget budget)
                                      before)))
                            (:assert
                             (check-before index (list (first arguments)) '())
                             (setf base (written-base base (list (base-fact (first arguments))) '()))
                             (multiple-value-bind (atom where) (split-fact-form (first arguments))
                               (assert-fact program atom :where where :budget budget))
                             (check index (program-delta program) before))
                            (:retract
                             (check-before index '() (list (first arguments)))
                             (setf base (written-base base '() (list (base-fact (first arguments)))))
                             (multiple-value-bind (atom where) (split-fact-form (first arguments))
                               (retract-fact program atom :where where :budget budget))
                             (check index (program-delta program) before))))))
             (nreverse report))))
    (if store-budget
        (call-answering-budgets #'run)
        (run))))

;;; Fixed programs

(defun band (relation lower upper)
  "The fact form of (RELATION ?x) for LOWER <= ?x <= UPPER."
  `(:constrained (,relation ?x) (>= ?x ,lower) (<= ?x ,upper)))

(defparameter *interval-rules*
  '((rule (in ?x) :- (iv ?x))
    (rule (shifted ?y) :- (iv ?x) (off ?d) (:where (= ?y (+ ?x ?d))))
    (rule (pair ?x ?y) :- (iv ?x) (iv ?y) (:where (<= (+ ?x 1) ?y)))
    (rule (hit ?k) :- (mark ?k ?v) (in ?v))
    (rule (miss ?k) :- (mark ?k ?v) (not (in ?v))))
  "Intervals as base facts, which may cover each other; a relation that copies them, one that shifts them, one
of two variables, and above them a ground join and a negation.")

(deftest an-update-gives-the-model-and-its-delta
  (let ((program (program :rules *interval-rules* :facts (list (band 'iv 0 10) '(mark a 4) '(mark b 12)))))
    (ok (same-facts-p (program-facts program)
                      (list (fact '(iv ?x) '(>= ?x 0) '(<= ?x 10)) (fact '(in ?x) '(>= ?x 0) '(<= ?x 10))
                            (base-fact '(:constrained (pair ?x ?y) (>= ?x 0) (<= ?y 10) (<= (+ ?x 1) ?y)))
                            (fact '(mark a 4)) (fact '(mark b 12)) (fact '(hit a)) (fact '(miss b)))))
    ;; one write: an offset comes, a mark goes, a mark comes
    (multiple-value-bind (delta complete-p)
        (update program :assert '((off 2) (mark c 7)) :retract '((mark b 12)))
      (ok (eq complete-p t))
      (ok (same-facts-p (delta-added delta)
                        (list (fact '(off 2)) (fact '(mark c 7)) (fact '(hit c))
                              (fact '(shifted ?y) '(>= ?y 2) '(<= ?y 12)))))
      (ok (same-facts-p (delta-removed delta) (list (fact '(mark b 12)) (fact '(miss b)))))
      (ok (sorted-p (delta-added delta)))
      (ok (sorted-p (delta-removed delta)))
      (ok (eq delta (program-delta program))))
    (ok (eq t (holds-p program '(shifted 12))))
    (ok (null (holds-p program '(miss b))))))

(deftest retracting-a-fact-that-covered-others-brings-them-back
  ;; the wide interval covers the two others, base facts themselves, and everything they derive
  (let ((program (program :rules *interval-rules* :facts (list (band 'iv 0 10) (band 'iv 2 5) '(iv 7)))))
    (ok (same-facts-p (facts-minus (program-facts program) (program-facts program :relation 'pair))
                      (list (fact '(iv ?x) '(>= ?x 0) '(<= ?x 10)) (fact '(in ?x) '(>= ?x 0) '(<= ?x 10)))))
    (let ((before (program-facts program))
          (delta (update program :retract (list (band 'iv 0 10)))))
      (ok (same-facts-p (facts-minus (program-facts program) (program-facts program :relation 'pair))
                        (list (fact '(iv ?x) '(>= ?x 2) '(<= ?x 5)) (fact '(iv 7))
                              (fact '(in ?x) '(>= ?x 2) '(<= ?x 5)) (fact '(in 7)))))
      (ok (same-facts-p (program-facts program :relation 'pair)
                        (list (base-fact '(:constrained (pair ?x ?y) (>= ?x 2) (<= ?y 5) (<= (+ ?x 1) ?y)))
                              (fact '(pair ?x 7) '(>= ?x 2) '(<= ?x 5)))))
      (ok (delta-law-p before (program-facts program) delta))
      (ok (member (fact '(iv 7)) (delta-added delta) :test #'constrained-fact=))
      (ok (member (fact '(in ?x) '(>= ?x 0) '(<= ?x 10)) (delta-removed delta) :test #'constrained-fact=))
      (ok (null (holds-p program '(in 6))))
      (ok (eq t (holds-p program '(in 7)))))))

(deftest a-derived-fact-that-was-covered-comes-back
  ;; (in ?x) for 0..10 follows from iv and covers (in ?x) for 2..5, which follows from jv and (in 7) from kv.
  ;; Neither base fact covers the other: with iv retracted the two derived facts come back from base facts
  ;; that were there all along.
  (let* ((rules '((rule (in ?x) :- (iv ?x)) (rule (in ?x) :- (jv ?x)) (rule (in ?x) :- (kv ?x))
                  (rule (twice ?y) :- (in ?x) (:where (= ?y (* 2 ?x))))))
         (facts (list (band 'iv 0 10) (band 'jv 2 5) '(kv 7)))
         (program (program :rules rules :facts facts)))
    (ok (same-facts-p (program-facts program :relation 'in) (list (fact '(in ?x) '(>= ?x 0) '(<= ?x 10)))))
    (ok (same-facts-p (program-facts program :relation 'twice)
                      (list (fact '(twice ?y) '(>= ?y 0) '(<= ?y 20)))))
    (let ((before (program-facts program))
          (delta (update program :retract (list (band 'iv 0 10)))))
      (ok (same-facts-p (program-facts program :relation 'in)
                        (list (fact '(in ?x) '(>= ?x 2) '(<= ?x 5)) (fact '(in 7)))))
      (ok (same-facts-p (program-facts program :relation 'twice)
                        (list (fact '(twice ?y) '(>= ?y 4) '(<= ?y 10)) (fact '(twice 14)))))
      (ok (delta-law-p before (program-facts program) delta))
      (ok (= 4 (length (delta-added delta))))
      (ok (= 3 (length (delta-removed delta))))
      (ok (every-fact-has-a-proof-p program))
      (ok (eq t (holds-p program '(in 7))))
      (ok (null (holds-p program '(in 6)))))
    (ok (null (run-writes rules facts `((:retract ,(band 'iv 0 10)) (:assert ,(band 'iv 0 10))
                                        (:update () (,(band 'jv 2 5) (kv 7)))
                                        (:retract ,(band 'iv 0 10))))))))

(deftest a-fact-with-another-derivation-stays
  ;; (path 1 3) follows from (edge 1 3) and from the two edges through 2: retracting either way
  ;; leaves it, and the proof it has afterwards rests on base facts of the program only
  (dolist (form '((edge 1 3) (edge 1 2) (edge 2 3)))
    (let* ((retracted (format nil "retracting ~S" form))
           (program (program :rules *closure-rules* :facts '((edge 1 2) (edge 2 3) (edge 1 3))))
           (before (program-facts program))
           (delta (update program :retract (list form))))
      (ok (eq t (holds-p program '(path 1 3))) retracted)
      (ok (delta-law-p before (program-facts program) delta) retracted)
      (ok (not (member (fact '(path 1 3)) (delta-removed delta) :test #'constrained-fact=)) retracted)
      (ok (null (delta-added delta)) retracted)
      (ok (= (length (delta-removed delta)) (if (equal form '(edge 1 3)) 1 2)) retracted)
      (let ((proof (explain program '(path 1 3))))
        (ok (check-proof program proof) retracted)
        (ok (every (lambda (leaf) (member leaf (program-base-facts program) :test #'constrained-fact=))
                   (proof-base-facts proof))
            retracted)
        (ok (not (member (base-fact form) (proof-base-facts proof) :test #'constrained-fact=))
            retracted))))
  ;; and with the last derivation gone, the fact goes
  (let* ((program (program :rules *closure-rules* :facts '((edge 1 2) (edge 2 3) (edge 1 3))))
         (first-delta (update program :retract '((edge 1 3))))
         (delta (update program :retract '((edge 1 2)))))
    (ok (equal (delta-form first-delta) '(:added () :removed ((edge 1 3)))))
    (ok (equal (delta-form delta) '(:added () :removed ((edge 1 2) (path 1 2) (path 1 3)))))
    (ok (null (holds-p program '(path 1 3))))
    (ok (typep (explain program '(path 1 3)) 'why-not))))

(deftest a-fact-that-widens-is-one-removed-and-one-added
  (let* ((program (program :rules '((rule (in ?x) :- (iv ?x))) :facts (list (band 'iv 0 10) '(tag a))))
         (delta (update program :assert (list (band 'iv 0 12)))))
    (ok (same-facts-p (delta-added delta)
                      (list (fact '(iv ?x) '(>= ?x 0) '(<= ?x 12)) (fact '(in ?x) '(>= ?x 0) '(<= ?x 12)))))
    (ok (same-facts-p (delta-removed delta)
                      (list (fact '(iv ?x) '(>= ?x 0) '(<= ?x 10)) (fact '(in ?x) '(>= ?x 0) '(<= ?x 10)))))
    ;; and narrows again when the wide fact goes
    (let ((back (update program :retract (list (band 'iv 0 12)))))
      (ok (same-facts-p (delta-added back) (delta-removed delta)))
      (ok (same-facts-p (delta-removed back) (delta-added delta))))))

(deftest a-write-that-changes-no-fact-of-the-model-has-an-empty-delta
  ;; a base fact that another one covers: the base facts change, the model does not
  (let* ((program (program :rules *interval-rules* :facts (list (band 'iv 0 10))))
         (facts (program-facts program)))
    (multiple-value-bind (delta complete-p) (update program :assert (list (band 'iv 2 5) '(iv 7)))
      (ok (eq t (delta-empty-p delta)))
      (ok (eq complete-p t)))
    (ok (= 3 (length (program-base-facts program))))
    (ok (same-facts-p (program-facts program) facts))
    (ok (eq t (delta-empty-p (update program :retract '((iv 7))))))
    (ok (same-facts-p (program-facts program) facts))))

(defparameter *taken-rules*
  '((rule (taken ?x) :- (range ?lo ?hi) (:where (<= ?lo ?x) (<= ?x ?hi)))
    (rule (free ?x) :- (candidate ?x) (not (taken ?x)))
    (rule (big ?x) :- (free ?x) (> ?x 5))
    (rule (blocked ?x) :- (candidate ?x) (not (free ?x)))
    (rule (before ?x ?y) :- (free ?x) (free ?y) (< ?x ?y)))
  "Three strata: a constrained relation, a negation over it, and a negation and built-ins over that.")

(deftest a-write-below-a-negation-adds-and-removes-above-it
  (let ((program (program :rules *taken-rules*
                          :facts '((range 5 9) (candidate 1) (candidate 7) (candidate 12)))))
    (ok (equal (patterns program 'free) '((free 1) (free 12))))
    (ok (equal (patterns program 'blocked) '((blocked 7))))
    ;; a fact added below removes what needed its absence
    (let ((delta (update program :assert '((range 0 2)))))
      (ok (same-facts-p (delta-removed delta) (list (fact '(free 1)) (fact '(before 1 12)))))
      (ok (same-facts-p (delta-added delta)
                        (list (fact '(range 0 2)) (fact '(taken ?x) '(>= ?x 0) '(<= ?x 2))
                              (fact '(blocked 1))))))
    ;; a fact removed below derives more above
    (let ((delta (update program :retract '((range 5 9)))))
      (ok (same-facts-p (delta-added delta)
                        (list (fact '(free 7)) (fact '(big 7)) (fact '(before 7 12)))))
      (ok (same-facts-p (delta-removed delta)
                        (list (fact '(range 5 9)) (fact '(taken ?x) '(>= ?x 5) '(<= ?x 9))
                              (fact '(blocked 7))))))
    (ok (equal (patterns program 'free) '((free 7) (free 12))))
    (ok (equal (patterns program 'big) '((big 7) (big 12))))))

(deftest retracting-and-asserting-again-gives-the-model-back
  (let* ((facts (list (band 'iv 0 10) (band 'iv 2 5) '(iv 12) '(off 1) '(mark a 3) '(mark b 11)))
         (program (program :rules *interval-rules* :facts facts))
         (model (program-facts program))
         (gone (update program :retract (list (band 'iv 0 10) '(off 1))))
         (back (update program :assert (list (band 'iv 0 10) '(off 1)))))
    (ok (not (delta-empty-p gone)))
    (ok (same-facts-p (program-facts program) model))
    (ok (same-facts-p (delta-added back) (delta-removed gone)))
    (ok (same-facts-p (delta-removed back) (delta-added gone)))
    (ok (every-fact-has-a-proof-p program))))

(deftest one-update-is-one-write
  ;; the same facts written one by one and in one update leave the same model; the update has one delta
  (let* ((initial (list (band 'iv 0 4) '(mark a 3) '(mark b 6)))
         (asserts (list (band 'iv 5 8) '(off 2) '(mark c 9)))
         (retracts (list (band 'iv 0 4) '(mark a 3)))
         (one (program :rules *interval-rules* :facts initial))
         (many (program :rules *interval-rules* :facts initial))
         (before (program-facts one))
         (delta (update one :assert asserts :retract retracts)))
    (dolist (form retracts) (update many :retract (list form)))
    (dolist (form asserts) (update many :assert (list form)))
    (ok (same-facts-p (program-facts one) (program-facts many)))
    (ok (delta-law-p before (program-facts one) delta))
    (ok (null (run-writes *interval-rules* initial (list (list :update asserts retracts)))))))

(deftest a-ground-program-without-constraints-never-asks-the-store-on-updates
  (let* ((store (make-counting-store))
         (rules (append *closure-rules*
                        '((rule (unreached ?x) :- (node ?x) (not (path 1 ?x)))
                          (rule (up ?x ?y) :- (edge ?x ?y) (< ?x ?y)))))
         (facts '((edge 1 2) (edge 2 3) (edge 3 4) (edge 4 2) (edge 5 6) (edge a b)
                  (node 1) (node 2) (node 3) (node 4) (node 5) (node 6) (node 7) (node a) (node b)))
         (program (program :rules rules :facts facts :store store)))
    (setf *sink* (list (update program :assert '((edge 6 1) (node 9)) :retract '((edge 1 2)))
                       (delta-form (program-delta program))
                       (update program :assert '((edge 1 2)))
                       (update program :retract '((edge 6 1) (node 9)))
                       (program-delta (assert-fact program '(edge 2 6)))
                       (program-delta (retract-fact program '(edge 2 6)))
                       (apply-delta (program-facts program) (program-delta program))
                       (explain program '(path 1 4))
                       (why-not program '(up 4 2))))
    (ok (zerop (counting-store-calls store)))
    (ok (equal (patterns program) (oracle-facts rules facts)))))

;;; The budget of a write

(defparameter *chain-rule*
  '(rule (n ?k ?y) :- (n ?k ?x) (lim ?k ?m) (:where (= ?y (+ ?x 1)) (<= ?y ?m)))
  "Chain K counts from its (n K i) up to its (lim K m): m - i steps of the budgeted relation n.")

(defun chains (&rest keys)
  "The chain a, which takes 5 steps, complete."
  (apply #'program :rules (list *chain-rule*) :facts '((n a 0) (lim a 5)) :budget 50 keys))

(defun covered-by-p (program full)
  "Every fact of PROGRAM holds in the program FULL."
  (every (lambda (f) (covered-by-model-p full f)) (program-facts program)))

(deftest a-write-stopped-at-its-step-budget
  (let ((program (chains))
        (full (program :rules (list *chain-rule*) :facts '((n a 0) (lim a 5) (n b 0) (lim b 8)) :budget 50)))
    (ok (eq t (program-complete-p program)))
    (ok (eql (program-steps program) 5))
    (let ((before (program-facts program)))
      (multiple-value-bind (values signals)
          (call-with-budget-handler (lambda () (update program :assert '((n b 0) (lim b 8)) :budget 3)))
        ;; the chain b alone takes 8 steps and both chains from nothing 13: the write stops either way
        (ok (equal signals '((:steps 3))))
        (ok (null (second values)))
        (ok (null (program-complete-p program)))
        (ok (eql (program-steps program) 3))
        ;; what is there holds, no fact covers another, and the delta is still the difference
        (ok (covered-by-p program full))
        (ok (no-fact-covers-another-p program))
        (ok (delta-law-p before (program-facts program) (first values)))
        (ok (eq t (holds-p program '(n b 0))))
        (ok (every-fact-has-a-proof-p program))))
    ;; the next write with room is evaluated from nothing and is complete
    (ok (null (run-writes (list *chain-rule*) '((n a 0) (lim a 5))
                          '((:update ((n c 0) (lim c 1)) ())))))
    (let ((before (program-facts program))
          (delta (update program :assert '((n c 0) (lim c 1)) :budget 50)))
      (ok (eq t (program-complete-p program)))
      (ok (same-facts-p (program-facts program)
                        (program-facts (program :rules (list *chain-rule*)
                                                :facts '((n a 0) (lim a 5) (n b 0) (lim b 8) (n c 0) (lim c 1))
                                                :budget 50))))
      (ok (= 20 (length (program-facts program))))
      (ok (delta-law-p before (program-facts program) delta)))))

(deftest store-value-continues-a-write
  (let ((program (chains)))
    (multiple-value-bind (values signals)
        (call-with-budget-handler (lambda () (update program :assert '((n b 0) (lim b 8)) :budget 3)) 100)
      (ok (equal signals '((:steps 3))))
      (ok (eq (second values) t))
      (ok (eq t (program-complete-p program)))
      (ok (same-facts-p (program-facts program)
                        (program-facts (program :rules (list *chain-rule*)
                                                :facts '((n a 0) (lim a 5) (n b 0) (lim b 8))
                                                :budget 50))))
      (ok (= 17 (length (program-facts program)))))))

(deftest a-write-is-charged-for-its-own-steps
  ;; the chain a took 5 steps; the chain b takes 2 of its own and 7 together with a.
  ;; How a backend evaluates a write is its own choice, so both outcomes of a
  ;; budget of 3 are right: complete within the budget, or stopped at the budget.
  (let ((program (chains)))
    (multiple-value-bind (values signals)
        (call-with-budget-handler (lambda () (update program :assert '((n b 0) (lim b 2)) :budget 3)))
      (cond ((second values)
             ;; the write fitted its budget: nothing was signalled and the model is whole
             (ok (null signals))
             (ok (eq (second values) t))
             (ok (<= 2 (program-steps program) 3))
             (ok (= 11 (length (program-facts program))))
             (ok (equal (fact-forms (delta-added (first values)))
                        '(((lim b 2)) ((n b 0)) ((n b 1)) ((n b 2)))))
             (ok (null (delta-removed (first values)))))
            (t
             ;; the write was evaluated from nothing, needs 7 steps and stops at 3
             (ok (equal signals '((:steps 3))))
             (ok (null (program-complete-p program)))
             (ok (eql (program-steps program) 3))))))
  ;; a write within the budget of the whole program is complete for every backend
  (let ((program (chains)))
    (multiple-value-bind (values signals)
        (call-with-budget-handler (lambda () (update program :assert '((n b 0) (lim b 2)) :budget 7)))
      (ok (null signals))
      (ok (eq (second values) t))
      (ok (<= 2 (program-steps program) 7))
      (ok (= 11 (length (program-facts program)))))))

;;; The store's budget during a write

(deftest-parametrize answered-store-signals-give-the-model-of-an-unlimited-store
    ((store-budget)
     :rows '((0) (1) (2) (3) (5)))
  (ok (null (run-writes *interval-rules*
                        (list (band 'iv 0 10) (band 'iv 2 5) '(mark a 3) '(off 1))
                        (list (list :update (list (band 'iv 4 12) '(mark b 11)) '())
                              (list :update '() (list (band 'iv 0 10)))
                              (list :assert (band 'iv 0 10))
                              (list :retract '(off 1))
                              (list :update (list '(off -2) '(iv 20)) (list (band 'iv 2 5))))
                        :store-budget store-budget))))

(deftest a-write-a-store-cannot-decide-is-stopped
  (let* ((store (make-counting-store))
         (program (program :rules *range-rules* :facts '((p 4)) :store store)))
    (ok (eq t (program-complete-p program)))
    (setf (counting-store-budget store) 0)
    (let ((before (program-facts program)))
      (multiple-value-bind (values signals)
          (call-with-budget-handler (lambda () (update program :assert '((p 2)))))
        (ok (equal (first signals) '(:store 0)))
        (ok (every (lambda (s) (equal s '(:store 0))) signals))
        (ok (null (second values)))
        (ok (null (program-complete-p program)))
        ;; nothing was guessed: what is there holds in the full model
        (ok (covered-by-p program (program :rules *range-rules* :facts '((p 4) (p 2)))))
        (ok (delta-law-p before (program-facts program) (first values)))))
    ;; with the store's budget back the next write is complete
    (setf (counting-store-budget store) nil)
    (update program :assert '((p 7)))
    (ok (eq t (program-complete-p program)))
    (ok (same-facts-p (program-facts program)
                      (program-facts (program :rules *range-rules* :facts '((p 4) (p 2) (p 7))))))))

;;; A write that is left

(defun left-p (thunk)
  "True when THUNK signals a budget condition; the handler leaves it by a non-local exit."
  (eq :left (block note-write
              (handler-bind ((constraint-logic-budget-exceeded
                               (lambda (c) (declare (ignore c)) (return-from note-write :left))))
                (funcall thunk)
                :returned))))

(deftest a-write-left-at-a-step-signal-leaves-the-program-as-it-was
  (let* ((program (chains))
         (state (program-state program))
         (delta (program-delta program)))
    (ok (left-p (lambda () (update program :assert '((n b 0) (lim b 4)) :budget 0))))
    (ok (equal (program-state program) state))
    (ok (eq (program-delta program) delta))
    (ok (left-p (lambda () (assert-fact program '(lim a 9) :budget 2))))
    (ok (left-p (lambda () (update program :assert '((n a -3)) :retract '((n a 0)) :budget 1))))
    (ok (equal (program-state program) state))
    (ok (eq (program-delta program) delta))
    (ok (every-fact-has-a-proof-p program))
    (ok (null (holds-p program '(n b 0))))
    ;; a later write gives the model from nothing
    (update program :assert '((n b 0) (lim b 4)) :budget 50)
    (ok (same-facts-p (program-facts program)
                      (program-facts (program :rules (list *chain-rule*)
                                              :facts '((n a 0) (lim a 5) (n b 0) (lim b 4)) :budget 50))))
    (ok (every-fact-has-a-proof-p program))))

(deftest a-write-left-at-a-store-signal-leaves-the-program-as-it-was
  (let* ((store (make-counting-store))
         (program (program :rules *interval-rules* :store store
                           :facts (list (band 'iv 0 10) (band 'iv 2 5) '(mark a 3) '(off 1))))
         (state (program-state program))
         (delta (program-delta program)))
    (setf (counting-store-budget store) 0)
    ;; left while a base fact is read, and left while the model changes
    (ok (left-p (lambda () (update program :assert (list (band 'iv 4 12))))))
    (ok (left-p (lambda () (update program :retract (list (band 'iv 0 10))))))
    (ok (left-p (lambda () (update program :assert '((off 3))))))
    (setf (counting-store-budget store) nil)
    (ok (equal (program-state program) state))
    (ok (eq (program-delta program) delta))
    (ok (every-fact-has-a-proof-p program))
    (update program :retract (list (band 'iv 0 10)) :assert '((off 3)))
    (ok (same-facts-p (program-facts program)
                      (program-facts (program :rules *interval-rules*
                                              :facts (list (band 'iv 2 5) '(mark a 3) '(off 1) '(off 3))))))))

;;; The model a backend is given

(defun proof-summary (proof)
  (list (fact-form (proof-fact proof))
        (and (proof-rule proof) (rule-form (proof-rule proof)))
        (proof-bindings proof) (proof-constraints proof) (proof-negated proof) (proof-builtins proof)
        (mapcar #'proof-summary (proof-premises proof))))

(defun model-summary (model)
  "The facts of MODEL, a model of the backend under test, and the proof of each, as lists."
  (mapcar (lambda (f) (list (fact-form f) (proof-summary (backend-explain *backend* model f))))
          (backend-facts *backend* model)))

(deftest a-write-leaves-the-model-before-it-alone
  ;; through the protocol: what was read before a write is still what it was
  (let* ((initial (list (band 'iv 0 10) (band 'iv 2 5) '(mark a 3) '(mark b 11) '(off 1)))
         (program (program :rules *interval-rules* :facts initial))
         (facts (program-facts program))
         (forms (fact-forms facts))
         (proofs (mapcar (lambda (f) (explain program f)) facts))
         (summaries (mapcar #'proof-summary proofs)))
    (update program :retract (list (band 'iv 0 10)) :assert '((mark c 4)))
    (ok (not (same-facts-p (program-facts program) facts)))
    (ok (equal (fact-forms facts) forms))
    (ok (equal (mapcar #'proof-summary proofs) summaries))
    ;; and at the backend: BACKEND-UPDATE does not change the model it is given
    (when (incremental-p)
      (let* ((rules (program-rules program))
             (store (exact-store))
             (old-base (mapcar #'base-fact initial))
             (retracted (list (base-fact (band 'iv 0 10))))
             (asserted (list (base-fact '(mark c 4))))
             (new-base (written-base old-base asserted retracted))
             (model (backend-evaluate *backend* rules old-base store :budget 100
                                                                     :budgeted (nth-value 1 (check-termination rules :facts old-base))))
             (summary (model-summary model)))
        (multiple-value-bind (new-model complete-p)
            (backend-update *backend* model rules new-base store
                            :asserted asserted :retracted retracted :budget 100
                            :budgeted (nth-value 1 (check-termination rules :facts new-base)))
          (ok (eq complete-p t))
          (ok (equal (model-summary model) summary))
          (ok (same-facts-p (backend-facts *backend* new-model) (program-facts program)))
          ;; the model before is still a ground for another write
          (multiple-value-bind (other-model other-complete-p)
              (backend-update *backend* model rules (written-base old-base '() (list (base-fact '(off 1)))) store
                              :asserted '() :retracted (list (base-fact '(off 1))) :budget 100
                              :budgeted (nth-value 1 (check-termination rules :facts old-base)))
            (ok (eq other-complete-p t))
            (ok (same-facts-p (backend-facts *backend* other-model)
                              (program-facts (program :rules *interval-rules*
                                                      :facts (remove '(off 1) initial :test #'equal)))))
            (ok (equal (model-summary model) summary))))))))

;;; Generated sequences of writes

(defun take (random list count)
  "COUNT distinct elements of LIST, all of it when it has fewer, picked by RANDOM."
  (let ((rest (copy-list list))
        (taken '()))
    (loop repeat (min count (length list))
          do (let ((x (pick random rest)))
               (push x taken)
               (setf rest (remove x rest :test #'equal :count 1))))
    (nreverse taken)))

(defun generated-writes (random pool initial count)
  "COUNT writes over the fact forms of POOL on a program whose base facts are INITIAL: single asserts and
retracts, batches, mixed updates, facts retracted and asserted again, facts in both lists, writes that change
nothing."
  (let ((base (copy-list initial))
        (gone '())
        (writes '()))
    (labels ((absent () (remove-if (lambda (f) (member f base :test #'equal)) pool))
             (note-write (asserts retracts)
               (setf base (append (remove-if (lambda (f) (member f retracts :test #'equal)) base)
                                  (remove-if (lambda (f)
                                               (and (member f base :test #'equal)
                                                    (not (member f retracts :test #'equal))))
                                             asserts)))
               (when retracts (setf gone retracts)))
             (one-assert ()
               ;; now and then a fact that is already a base fact
               (let ((form (pick random (or (if (zerop (funcall random 5)) base (absent)) pool))))
                 (note-write (list form) '())
                 (list :assert form)))
             (one-retract ()
               (let ((form (pick random (if (zerop (funcall random 6)) pool base))))
                 (note-write '() (list form))
                 (list :retract form)))
             (batch (asserts retracts)
               (note-write asserts retracts)
               (list :update asserts retracts)))
      (loop repeat count
            do (push (if (null base)
                         (batch (take random pool 3) '())
                         (ecase (funcall random 8)
                           (0 (one-assert))
                           (1 (one-retract))
                           (2 (batch (take random (absent) (+ 2 (funcall random 2))) '()))
                           (3 (batch '() (take random base (+ 2 (funcall random 2)))))
                           ((4 5) (batch (take random (absent) (+ 1 (funcall random 2)))
                                         (take random base (+ 1 (funcall random 2)))))
                           ;; what the last retraction took comes back
                           (6 (batch (or gone (take random (absent) 1)) (take random base 1)))
                           ;; a fact in both lists
                           (7 (let ((both (pick random base)))
                                (batch (cons both (take random (absent) 1))
                                       (cons both (take random (remove both base :test #'equal) 1)))))))
                     writes))
      (nreverse writes))))

(defun generated-defects (seed rules pool initial-count &key (writes 6) (budget 300))
  "RUN-WRITES on RULES for the sequence of SEED over POOL, starting from INITIAL-COUNT facts of it."
  (let* ((random (make-random seed))
         (initial (take random pool initial-count)))
    (run-writes rules initial (generated-writes random pool initial writes) :budget budget)))

(defun seeds (from to)
  (loop for seed from from to to collect (list seed)))

;; plain Datalog: recursion, negation, built-ins on numbers and symbols
(deftest-parametrize generated-writes-on-plain-programs
    ((seed) :rows (seeds 1 40))
  (multiple-value-bind (rules facts) (generated-program seed)
    (let* ((random (make-random (+ 1000 seed)))
           (all (append (loop for a in *generated-domain*
                              append (loop for b in *generated-domain* collect (list 'e a b)))
                        (loop for a in *generated-domain* collect (list 'v a))))
           (pool (remove-duplicates (append facts (take random all 8)) :test #'equal :from-end t)))
      (ok (null (run-writes rules facts (generated-writes random pool facts 6)))))))

;; the panels: constrained facts that cover each other, derived from ground base facts
(defparameter *panel-pool*
  '((min-width nav 200) (min-width nav 300) (min-width main 400) (min-width main 100) (min-width side 100)
    (min-width foot 950) (slot-width left 320) (slot-width right 900) (slot-width top 500)
    (slot-width left 250) (window-width small 500) (window-width big 1200) (window-width small 420)))

(deftest-parametrize generated-writes-on-the-panels
    ((seed) :rows (seeds 1 30))
  (ok (null (generated-defects seed *panel-rules* *panel-pool* 6))))

;; intervals as base facts that cover each other, a ground join and a negation above them
(defparameter *interval-pool*
  (list (band 'iv 0 10) (band 'iv 2 5) (band 'iv 4 8) (band 'iv 9 14) (band 'iv 7 7) '(iv 3) '(iv 12)
        '(:constrained (iv ?x) (>= ?x 11)) '(:constrained (iv ?x) (<= ?x 1))
        '(mark a 1) '(mark b 6) '(mark c 13) '(mark d 20) '(off 1) '(off -2)))

(deftest-parametrize generated-writes-on-intervals
    ((seed) :rows (seeds 1 40))
  (ok (null (generated-defects seed *interval-rules* *interval-pool* 5))))

;; a recursion that subsumption ends: reaching under a deadline, over cycles
(defparameter *reach-pool*
  '((start a) (start c) (edge a b 3) (edge b a 2) (edge b c 4) (edge c d 5) (edge a e 9) (edge e f 1)
    (edge f a 1) (edge c a 1) (edge d b 2) (edge a c 8) (edge e d 3)))

(deftest-parametrize generated-writes-on-reaching-under-a-deadline
    ((seed) :rows (seeds 1 20))
  (ok (null (generated-defects seed *reach-rules* *reach-pool* 5))))

;; a recursion over constrained base facts: the cost of a path over links whose cost is an interval
(defparameter *cost-rules*
  '((rule (path ?x ?y ?c) :- (link ?x ?y ?c))
    (rule (path ?x ?z ?c) :- (path ?x ?y ?c1) (link ?y ?z ?c2) (:where (= ?c (+ ?c1 ?c2))))))

(defun link (from to lower upper)
  `(:constrained (link ,from ,to ?c) (>= ?c ,lower) (<= ?c ,upper)))

(defparameter *link-pool*
  (list (link 0 1 1 3) (link 1 2 2 4) (link 0 2 3 9) (link 2 3 1 1) (link 1 3 2 6) (link 3 4 1 2)
        (link 0 1 2 2) (link 1 2 1 6) (link 2 4 2 5) (link 0 3 4 12) (link 0 4 1 20)))

(deftest-parametrize generated-writes-on-paths-over-interval-links
    ((seed) :rows (seeds 1 20))
  (ok (null (generated-defects seed *cost-rules* *link-pool* 4))))

;; a relation that widens until one fact covers the rest, with a constrained rule, a join and a negation above
(defparameter *widen-rules*
  '((rule (r ?x) :- (r ?y) (:where (>= ?x ?y) (<= ?x 10)))
    (rule (top ?x) :- (r ?x) (:where (>= ?x 9)))
    (rule (low ?k) :- (probe ?k) (r ?k))
    (rule (out ?k) :- (probe ?k) (not (r ?k)))))

(defparameter *widen-pool*
  (list '(r 0) '(r 3) '(r 5) '(r 8) '(r 11) '(r 12) (band 'r 2 4) (band 'r 6 14)
        '(probe 1) '(probe 4) '(probe 9) '(probe 13)))

(deftest-parametrize generated-writes-on-a-relation-that-widens
    ((seed) :rows (seeds 1 30))
  (ok (null (generated-defects seed *widen-rules* *widen-pool* 4))))

;; three strata: negation over a constrained relation, and negation and built-ins on numbers over that
(defparameter *taken-pool*
  '((range 0 2) (range 5 9) (range 4 6) (range 11 11) (range 8 12)
    (candidate 1) (candidate 3) (candidate 5) (candidate 7) (candidate 9) (candidate 11) (candidate 12)))

(deftest-parametrize generated-writes-below-negation
    ((seed) :rows (seeds 1 40))
  (ok (null (generated-defects seed *taken-rules* *taken-pool* 5))))

;;; The state before a write, for every kind of write (after the programs above, which it uses)

(defparameter *kinds-of-writes*
  `((:assert ,*interval-rules* (,(band 'iv 2 5) (mark a 3) (off 1)) (,(band 'iv 7 9) (mark b 8)) () 300)
    (:retract ,*interval-rules* (,(band 'iv 2 5) ,(band 'iv 7 9) (mark a 3) (off 1)) () (,(band 'iv 7 9)) 300)
    (:batch ,*interval-rules* (,(band 'iv 2 5) (mark a 3) (off 1))
            (,(band 'iv 1 3) (mark c 8)) (,(band 'iv 2 5) (off 1)) 300)
    (:stopped-at-its-budget (,*chain-rule*) ((n a 0) (lim a 5)) ((n b 0) (lim b 8)) () 3)
    (:below-negation ,*interval-rules* (,(band 'iv 2 5) (mark a 3) (mark b 11))
                     (,(band 'iv 10 12)) (,(band 'iv 2 5)) 300)
    (:covered-facts-come-back ,*interval-rules* (,(band 'iv 0 10) ,(band 'iv 2 5) (iv 7) (mark a 3))
                              () (,(band 'iv 0 10)) 300)
    (:a-fact-that-widens ,*widen-rules* ((r 3) (probe 2) (probe 5)) ((r 1)) () 300))
  "One write of each kind: (kind rules facts asserts retracts budget).")

(deftest-parametrize the-state-before-a-write-answers-as-before
    ((kind rules initial asserts retracts budget) :rows *kinds-of-writes*)
  (let ((kind (string-downcase kind))
        (checked (program-rules (program :rules rules :facts initial :budget 300)))
        (base (mapcar #'base-fact initial))
        (asserted (mapcar #'base-fact asserts))
        (retracted (mapcar #'base-fact retracts)))
    ;; at the backend: the model handed to BACKEND-UPDATE answers as before, whether the update ran to its
    ;; end, stopped at its budget or was left at the n-th signal
    (ok (null (backend-write-defects checked base asserted retracted :budget budget)) kind)
    (dolist (n '(0 1 2 4 8))
      (ok (null (backend-write-defects checked base asserted retracted :budget budget :leave-after n)) kind))
    ;; through the protocol: a write that is left leaves a program that answers as before
    (multiple-value-bind (defects left)
        (left-write-defects rules initial asserts retracts :leave-after '(0 1 2 4 8 16))
      (ok (null defects) kind)
      (ok left kind))))
