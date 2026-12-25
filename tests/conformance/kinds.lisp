(in-package #:constraint-logic-protocol/conformance)

;;; CL3: integer and Boolean variables. Programs whose rules and facts declare kinds are held against a
;;; brute-force oracle: the grounded plain-Datalog version on a small grid, and the points of every fact of the
;;; model counted one by one. A point that is not an integer at an integer variable's place never holds. The same
;;; programs run on a store with a zero-one backend and give the same models; the CL1 oracle of writes runs on
;;; them too.

(eval-when (:compile-toplevel :load-toplevel :execute)
  ;; what the protocol's own tests use too; tests/conformance/package.lisp is sealed, so they are exported here
  (export '(counting-backend make-counting-backend counting-backend-integer-searches
            counting-backend-other-questions kind-store constraint-true-p assignments atoms-of half-grid)))

;;; A store with and without a zero-one backend

(defun kind-store (&key zero-one budget backend zero-one-backend)
  "A store on a fresh exact simplex backend (or BACKEND); with ZERO-ONE also a SAT bridge for 0-1 questions (or
ZERO-ONE-BACKEND)."
  (let ((backend (or backend (make-instance 'simplex:simplex-backend)))
        (zero-one-backend (or zero-one-backend
                              (and zero-one (make-instance 'optimize-protocol/sat:sat-bridge-backend)))))
    (if zero-one-backend
        (make-store :backend backend :budget budget :zero-one-backend zero-one-backend)
        (make-store :backend backend :budget budget))))

;;; An optimize-protocol backend that counts what it is asked, written with optimize-protocol's backend protocol

(defclass counting-backend ()
  ((inner :initarg :inner :reader counting-backend-inner)
   (integer-searches :initform 0 :accessor counting-backend-integer-searches)
   (other-questions :initform 0 :accessor counting-backend-other-questions))
  (:documentation "An optimize-protocol backend that hands every question to INNER. It counts the integer
searches (BACKEND-SOLVE of a problem that requires :INTEGER) and, apart, every other question."))

(defun make-counting-backend (&optional (inner (make-instance 'simplex:simplex-backend)))
  (make-instance 'counting-backend :inner inner))

(defmethod op:backend-capabilities ((backend counting-backend))
  (op:backend-capabilities (counting-backend-inner backend)))

(defmethod op:backend-solve ((backend counting-backend) problem &key budget)
  (if (member :integer (op:problem-requirements problem))
      (incf (counting-backend-integer-searches backend))
      (incf (counting-backend-other-questions backend)))
  (op:backend-solve (counting-backend-inner backend) problem :budget budget))

(defmethod op:backend-implied-bounds ((backend counting-backend) problem expression &key budget)
  (incf (counting-backend-other-questions backend))
  (op:backend-implied-bounds (counting-backend-inner backend) problem expression :budget budget))

(defmethod op:backend-entails-p ((backend counting-backend) problem constraint &key budget)
  (incf (counting-backend-other-questions backend))
  (op:backend-entails-p (counting-backend-inner backend) problem constraint :budget budget))

(defmethod op:backend-project ((backend counting-backend) problem variables &key budget)
  (incf (counting-backend-other-questions backend))
  (op:backend-project (counting-backend-inner backend) problem variables :budget budget))

;;; The counting store of the suite answers the new questions of a store too

(defmethod store-optimize ((store counting-store) constraints sense expression &key budget)
  (store-optimize (counting-store-inner store) constraints sense expression :budget (counted store budget)))

(defmethod store-zero-one-backend ((store counting-store))
  (store-zero-one-backend (counting-store-inner store)))

;;; The brute-force oracle: constraints with kinds, evaluated at points

(defun half-grid (from to)
  "FROM, FROM + 1/2, ... TO."
  (loop for i from (* 2 from) to (* 2 to) collect (/ i 2)))

(defun variables-in (form)
  "The variables of FORM, each once, in the order of their first occurrence."
  (let ((found '()))
    (labels ((walk (x)
               (cond ((lp:logic-variable-p x) (pushnew x found))
                     ((consp x) (walk (car x)) (walk (cdr x))))))
      (walk form))
    (nreverse found)))

(defun value-at (expression bindings)
  "The value of the linear EXPRESSION under BINDINGS, an alist of variables and numbers; a leaf that is neither a
number nor bound is itself."
  (cond ((realp expression) (rational expression))
        ((atom expression) (let ((binding (assoc expression bindings)))
                             (if binding (cdr binding) expression)))
        (t (let ((arguments (mapcar (lambda (e) (value-at e bindings)) (rest expression))))
             (ecase (first expression)
               (+ (reduce #'+ arguments))
               (- (if (rest arguments) (reduce #'- arguments) (- (first arguments))))
               (* (reduce #'* arguments)))))))

(defun constraint-true-p (constraint bindings)
  "Does CONSTRAINT, a comparison or a kind declaration, hold under BINDINGS? One over what is not a number does
not."
  (let ((values (mapcar (lambda (e) (value-at e bindings)) (rest constraint))))
    (and (every #'rationalp values)
         (ecase (first constraint)
           (:integer (integerp (first values)))
           (:boolean (and (member (first values) '(0 1)) t))
           (<= (<= (first values) (second values)))
           (>= (>= (first values) (second values)))
           (= (= (first values) (second values)))))))

(defun assignments (variables values)
  "Every alist that gives each of VARIABLES one of VALUES."
  (if (null variables)
      (list '())
      (loop for others in (assignments (rest variables) values)
            append (loop for value in values collect (acons (first variables) value others)))))

(defun atoms-of (pattern constraints values)
  "The ground atoms of PATTERN at the points of VALUES where CONSTRAINTS hold: every variable ranges over VALUES,
the ones that are not in PATTERN too."
  (let ((atoms '()))
    (dolist (assignment (assignments (variables-in (list pattern constraints)) values) (nreverse atoms))
      (when (every (lambda (constraint) (constraint-true-p constraint assignment)) constraints)
        (pushnew (sublis assignment pattern) atoms :test #'equal)))))

(defun fact-atoms (fact values)
  (atoms-of (constrained-fact-pattern fact) (constrained-fact-constraints fact) values))

(defun model-defects (program holds atoms values)
  "What PROGRAM gets wrong against the oracle HOLDS, a function of a ground atom, as (law atom ...) lists; NIL
when nothing. ATOMS are the ground atoms asked one by one, the ones outside the integers among them; VALUES are
the numbers the points of every fact of the model are counted over.
  :holds     HOLDS-P of an atom of ATOMS is not the oracle's answer, or is not decided
  :too-much  a point of a fact of the model that the oracle does not derive
  :missing   an atom of ATOMS the oracle derives that is a point of no fact of the model
  :covers    a fact of the model that covers another"
  (let* ((facts (program-facts program))
         (points (make-hash-table :test #'equal))
         (defects '()))
    (dolist (f facts)
      (dolist (atom (fact-atoms f values))
        (setf (gethash atom points) t)
        (unless (funcall holds atom) (push (list :too-much atom) defects))))
    (dolist (atom atoms)
      (multiple-value-bind (holds-p decided-p) (holds-p program atom)
        (unless (and decided-p (eq (and holds-p t) (funcall holds atom)))
          (push (list :holds atom) defects)))
      (when (and (funcall holds atom) (not (gethash atom points)))
        (push (list :missing atom) defects)))
    (unless (no-fact-covers-another-p program)
      (push (list :covers) defects))
    (nreverse defects)))

(defun kind-program (rules facts &rest keys &key zero-one &allow-other-keys)
  "The program of RULES and FACTS on the backend under test, on a store with a zero-one backend when ZERO-ONE."
  (apply #'make-program :backend *backend* :rules rules :facts facts :store (kind-store :zero-one zero-one)
         (loop for (key value) on keys by #'cddr unless (eq key :zero-one) append (list key value))))

(defun grid-atoms (relation &rest columns)
  "The atoms of RELATION over the product of COLUMNS, lists of constants."
  (if (null columns)
      (list (list relation))
      (loop for atom in (apply #'grid-atoms relation (butlast columns))
            append (loop for value in (car (last columns)) collect (append atom (list value))))))

;;; Slots: integer points of windows, a join of two integer facts, a sum

(defparameter *slot-rules*
  '((rule (slot ?t) :- (window ?lo ?hi) (:where (:integer ?t) (>= (* 2 ?t) ?lo) (<= (* 2 ?t) ?hi)))
    (rule (pair ?a ?b) :- (slot ?a) (slot ?b) (:where (<= (+ ?a 2) ?b)))
    (rule (total ?s) :- (slot ?a) (slot ?b) (:where (:integer ?s) (= ?s (+ ?a ?b)))))
  "A slot is an integer whose double is in a window; pairs of slots two apart; the sums of two slots.")

(defparameter *slot-grounded*
  '((rule (slot ?t) :- (window ?lo ?hi) (num ?t) (sum ?t ?t ?d) (>= ?d ?lo) (<= ?d ?hi))
    (rule (pair ?a ?b) :- (slot ?a) (slot ?b) (sum ?a 2 ?c) (<= ?c ?b))
    (rule (total ?s) :- (slot ?a) (slot ?b) (sum ?a ?b ?s))))

(defparameter *slot-facts* '((window 1 9) (window 20 21)))

(defun slot-oracle (facts)
  (oracle-holds *slot-grounded* (append facts (number-facts 0 12) (sum-facts 0 12))))

(defun slot-atoms ()
  (append (grid-atoms 'slot (half-grid 0 12))
          (grid-atoms 'pair (numbers 0 11) (numbers 0 11))
          (grid-atoms 'pair '(1 3/2 2) '(3 7/2 4 10))
          (grid-atoms 'total (half-grid 0 21))))

(deftest-parametrize integer-slots
    ((zero-one) :rows '((nil) (t)))
  (let ((program (kind-program *slot-rules* *slot-facts* :zero-one zero-one)))
    (ok (eq (program-complete-p program) t))
    ;; 2t in [1, 9]: t = 1..4, the bounds written are the integers 1 and 4, not 1/2 and 9/2; 2t in [20, 21]:
    ;; t = 10, one value, so a number in the pattern
    (ok (same-facts-p (program-facts program :relation 'slot)
                      (list (fact '(slot 10))
                            (fact '(slot ?t) '(:integer ?t) '(>= ?t 1) '(<= ?t 4)))))
    ;; a + 2 <= b over 1..4: a is 1 or 2, b is 3 or 4; with b = 10 every a
    (ok (same-facts-p (program-facts program :relation 'pair)
                      (list (fact '(pair ?a 10) '(:integer ?a) '(>= ?a 1) '(<= ?a 4))
                            (fact '(pair ?a ?b) '(:integer ?a) '(:integer ?b) '(>= ?a 1) '(<= ?a 2) '(>= ?b 3) '(<= ?b 4)
                                  '(<= (+ (* 1 ?a) (* -1 ?b)) -2)))))
    ;; the slots a and b are eliminated from the sums: 2..8, 11..14 and 20
    (ok (same-facts-p (program-facts program :relation 'total)
                      (list (fact '(total 20))
                            (fact '(total ?s) '(:integer ?s) '(>= ?s 2) '(<= ?s 8))
                            (fact '(total ?s) '(:integer ?s) '(>= ?s 11) '(<= ?s 14)))))
    (ok (null (model-defects program (slot-oracle *slot-facts*) (slot-atoms) (half-grid 0 21))))
    ;; a point that is not an integer does not hold, though the relaxation has it
    (ok (equal (multiple-value-list (holds-p program '(slot 5/2))) '(nil t)))
    (ok (equal (multiple-value-list (holds-p program '(pair 3/2 7/2))) '(nil t)))
    (ok (equal (multiple-value-list (holds-p program '(slot 4))) '(t t)))
    (ok (every-fact-has-a-proof-p program))))

(deftest a-set-with-points-and-no-integer-point-is-not-derived
  ;; 2t = 1, and 4t in [5, 7]: the relaxation has points, the integers have none
  (let ((program (kind-program '((rule (slot ?t) :- (window ?lo ?hi)
                                  (:where (:integer ?t) (>= (* 2 ?t) ?lo) (<= (* 2 ?t) ?hi)))
                                 (rule (quarter ?t) :- (window ?lo ?hi)
                                  (:where (:integer ?t) (>= (* 4 ?t) ?lo) (<= (* 4 ?t) ?hi)))
                                 (rule (some-slot) :- (slot ?t)))
                               '((window 1 1) (window 5 7)))))
    (ok (eq (program-complete-p program) t))
    ;; 2t in [5, 7] is t = 3; nothing else
    (ok (same-facts-p (program-facts program)
                      (list (fact '(slot 3)) (fact '(some-slot)) (fact '(window 1 1)) (fact '(window 5 7)))))
    (ok (equal (multiple-value-list (holds-p program '(quarter 3/2))) '(nil t)))
    (ok (null (query program '(quarter ?t))))))

(deftest a-kind-on-a-constant
  ;; a kind over a variable that a body atom binds: it holds for an integer (0 or 1 for a Boolean), it does not
  ;; hold for another number or for what is not a number, and nothing is signalled
  (let ((program (kind-program '((rule (whole ?x) :- (v ?x) (:where (:integer ?x)))
                                 (rule (bit ?x) :- (v ?x) (:where (:boolean ?x))))
                               '((v 0) (v 1) (v 2) (v -3) (v 1/2) (v 2.0) (v 2.5) (v a) (v "one")))))
    (ok (equal (fact-forms (program-facts program :relation 'whole)) '(((whole -3)) ((whole 0)) ((whole 1)) ((whole 2)))))
    (ok (equal (fact-forms (program-facts program :relation 'bit)) '(((bit 0)) ((bit 1)))))))

(deftest an-integer-with-no-upper-bound
  ;; the least value is found, the search for the greatest proves there is none
  (let ((program (kind-program '((rule (slot ?t) :- (from ?lo) (:where (:integer ?t) (>= (* 2 ?t) ?lo)))
                                 (rule (after ?t) :- (slot ?t) (:where (>= ?t 10))))
                               '((from 7)))))
    (ok (same-facts-p (program-facts program :relation 'slot)
                      (list (fact '(slot ?t) '(:integer ?t) '(>= ?t 4)))))
    (ok (same-facts-p (program-facts program :relation 'after)
                      (list (fact '(after ?t) '(:integer ?t) '(>= ?t 10)))))
    (ok (eq t (holds-p program '(slot 1000))))
    (ok (null (holds-p program '(slot 9/2))))
    (ok (null (holds-p program '(slot 3))))))

;;; Real and integer variables together

(defparameter *load-rules*
  '((rule (load ?n ?w) :- (item ?base) (:where (:integer ?n) (>= ?n 1) (<= ?n 3) (= ?w (+ ?base (* 3/2 ?n)))))
    (rule (heavy ?n) :- (load ?n ?w) (:where (>= ?w 7/2)))
    (rule (room ?n ?r) :- (load ?n ?w) (:where (= ?r (- 5 ?w)) (>= ?r 1)))
    (rule (cut ?n ?x) :- (load ?n ?w) (:where (>= ?x 0) (<= ?x ?w))))
  "A count of pieces, an integer, and what they weigh, a real number; a real variable that is eliminated, one
that is computed and one that is free under a bound that depends on the integer.")

(defparameter *load-facts* '((item 0) (item 1/2)))

(defun load-oracle ()
  (oracle-holds '((rule (load ?n ?w) :- (item ?base) (num ?n) (>= ?n 1) (<= ?n 3) (weight ?base ?n ?w))
                  (rule (heavy ?n) :- (load ?n ?w) (>= ?w 7/2))
                  (rule (room ?n ?r) :- (load ?n ?w) (left ?w ?r) (>= ?r 1))
                  (rule (cut ?n ?x) :- (load ?n ?w) (val ?x) (<= ?x ?w)))
                (append *load-facts*
                        (number-facts 0 5)
                        (loop for base in '(0 1/2)
                              append (loop for n from 0 to 5 collect (list 'weight base n (+ base (* 3/2 n)))))
                        (loop for w in (half-grid 0 9) collect (list 'left w (- 5 w)))
                        (loop for x in (half-grid 0 6) collect (list 'val x)))))

(deftest-parametrize real-and-integer-variables-together
    ((zero-one) :rows '((nil) (t)))
  (let ((program (kind-program *load-rules* *load-facts* :zero-one zero-one)))
    (ok (eq (program-complete-p program) t))
    ;; w is eliminated exactly: 3/2 n >= 7/2 is n = 3, 1/2 + 3/2 n >= 7/2 is n = 2 or 3, which covers it
    (ok (same-facts-p (program-facts program :relation 'heavy)
                      (list (fact '(heavy ?n) '(:integer ?n) '(>= ?n 2) '(<= ?n 3)))))
    (ok (= 2 (length (program-facts program :relation 'load))))
    ;; every fact declares n and not w, r or x
    (ok (every (lambda (f)
                 (equal (remove-if-not (lambda (c) (member (first c) '(:integer :boolean)))
                                       (constrained-fact-constraints f))
                        (list (list :integer (second (constrained-fact-pattern f))))))
               (append (program-facts program :relation 'load) (program-facts program :relation 'room)
                       (program-facts program :relation 'cut))))
    (ok (null (model-defects program (load-oracle)
                             (append (grid-atoms 'load '(0 1 3/2 2 5/2 3 4) (half-grid 0 6))
                                     (grid-atoms 'heavy (half-grid 0 4))
                                     (grid-atoms 'room '(0 1 3/2 2 3) (half-grid 0 5))
                                     (grid-atoms 'cut '(0 1 3/2 2 3 4) (half-grid 0 6)))
                             (half-grid 0 6))))
    ;; the written bounds of the real variable are attained too: n = 1..3 and w = 3/2 n
    (ok (equal (multiple-value-list
                (fact-bounds (find-if (lambda (f)
                                        (member '(load 1 3/2) (fact-atoms f (half-grid 0 6)) :test #'equal))
                                      (program-facts program :relation 'load))
                             '?w :store (kind-store)))
               '(3/2 9/2 :bounds)))
    ;; a real point of the free variable holds, at an integer count only
    (ok (eq t (holds-p program '(cut 2 11/4))))
    (ok (null (holds-p program '(cut 3/2 1))))
    (ok (every-fact-has-a-proof-p program))))

;;; A schedule: integer start slots and a Boolean choice of machine

(defparameter *schedule-rules*
  '((rule (runs ?j ?b ?s) :- (job ?j ?release ?due)
     (:where (:boolean ?b) (:integer ?s) (>= ?s (+ ?release (* 3 ?b))) (<= (+ ?s 4) (+ ?due (* 2 ?b)))))
    (rule (ready ?j) :- (runs ?j ?b ?s))
    (rule (late ?j) :- (job ?j ?release ?due) (not (ready ?j)))
    (rule (fast ?j ?s) :- (runs ?j 1 ?s))
    (rule (both ?b ?s ?t) :- (runs a ?b ?s) (runs b ?b ?t) (:where (>= ?t (+ ?s 2)))))
  "A job runs on the slow machine (b = 0) for 4 slots from its release, or on the fast one (b = 1), which is
free from 3 slots after the release and takes 2 slots; it ends by its due slot. BOTH: the jobs a and b on the
same machine, b starting at least 2 slots after a.")

(defparameter *schedule-facts* '((job a 0 6) (job b 2 7) (job c 1 4)))

(defun schedule-oracle ()
  (oracle-holds '((rule (runs ?j ?b ?s) :- (job ?j ?release ?due) (bit ?b) (num ?s)
                   (earliest ?release ?b ?l) (>= ?s ?l) (sum ?s 4 ?e) (latest ?due ?b ?h) (<= ?e ?h))
                  (rule (ready ?j) :- (runs ?j ?b ?s))
                  (rule (late ?j) :- (job ?j ?release ?due) (not (ready ?j)))
                  (rule (fast ?j ?s) :- (runs ?j 1 ?s))
                  (rule (both ?b ?s ?t) :- (runs a ?b ?s) (runs b ?b ?t) (sum ?s 2 ?u) (>= ?t ?u)))
                (append *schedule-facts* '((bit 0) (bit 1)) (number-facts 0 8) (sum-facts 0 8)
                        (loop for (nil nil release due) in *schedule-facts*
                              append (loop for b in '(0 1)
                                           collect (list 'earliest release b (+ release (* 3 b)))
                                           collect (list 'latest due b (+ due (* 2 b))))))))

(deftest-parametrize a-schedule-with-integer-slots-and-a-boolean-choice
    ((zero-one) :rows '((nil) (t)))
  (let ((program (kind-program *schedule-rules* *schedule-facts* :zero-one zero-one)))
    (ok (eq (program-complete-p program) t))
    ;; a: slow from 0..2, fast from 3..4; b: slow from 2..3, fast at 5; c: neither (1 > 0 and 4 > 2)
    (ok (same-facts-p (append (program-facts program :relation 'ready) (program-facts program :relation 'late)
                              (program-facts program :relation 'fast))
                      (list (fact '(ready a)) (fact '(ready b)) (fact '(late c))
                            (fact '(fast a ?s) '(:integer ?s) '(>= ?s 3) '(<= ?s 4))
                            (fact '(fast b 5)))))
    ;; the Boolean is written as an integer with its bounds
    (ok (= 2 (length (program-facts program :relation 'runs))))
    (ok (every (lambda (f)
                 (let ((b (third (constrained-fact-pattern f)))
                       (constraints (constrained-fact-constraints f)))
                   (and (notany (lambda (c) (eq (first c) :boolean)) constraints)
                        (lp:logic-variable-p b)
                        (member (list :integer b) constraints :test #'equal)
                        (equal (multiple-value-list (fact-bounds f b :store (kind-store))) '(0 1 :bounds)))))
               (program-facts program :relation 'runs)))
    (ok (null (model-defects program (schedule-oracle)
                             (append (grid-atoms 'runs '(a b c) '(0 1/2 1 2) (half-grid 0 6))
                                     (grid-atoms 'both '(0 1/2 1) (numbers 0 5) (numbers 0 6))
                                     (grid-atoms 'fast '(a b c) (half-grid 0 6))
                                     (grid-atoms 'ready '(a b c))
                                     (grid-atoms 'late '(a b c)))
                             (half-grid 0 6))))
    ;; (0 0 2) (0 0 3) (0 1 3) on the slow machine, (1 3 5) on the fast one
    (ok (equal (fact-forms (query program '(both 1 ?s ?t))) '(((both 1 3 5)))))
    (ok (equal (multiple-value-list (holds-p program '(both 1/2 1 4))) '(nil t)))
    (ok (every-fact-has-a-proof-p program))))

;;; Elimination that is not exact is refused

(deftest an-integer-variable-that-cannot-be-eliminated-exactly-stops-the-evaluation
  ;; x = 2y, y in 0..5: the x are the even numbers of 0..10, which no fact of this store can say
  (ok (eq :integer-elimination
          (handler-case (progn (setf *sink* (kind-program '((rule (even ?x) :- (half ?lo ?hi)
                                                             (:where (:integer ?x) (:integer ?y) (>= ?y ?lo)
                                                              (<= ?y ?hi) (= ?x (* 2 ?y)))))
                                                          '((half 0 5))))
                               :no-error)
            (constraint-logic-unsupported (c) (constraint-logic-unsupported-feature c)))))
  ;; with one value for y there is nothing to eliminate
  (ok (equal (fact-forms (program-facts (kind-program '((rule (even ?x) :- (half ?lo ?hi)
                                                         (:where (:integer ?x) (:integer ?y) (>= ?y ?lo)
                                                          (<= ?y ?hi) (= ?x (* 2 ?y)))))
                                                      '((half 3 3)))
                                        :relation 'even))
             '(((even 6))))))

;;; Why not: integrality is part of the reason

(defun kind-entry-p (entry) (and (member (first (first entry)) '(:integer :boolean)) t))

(defun core-irreducible-given-kinds-p (core)
  "The rows of CORE cannot hold together over the integer points its kind declarations ask for, and can with any
one row left out; the kind declarations come after the rows."
  (let ((rows (remove-if #'kind-entry-p core))
        (kinds (remove-if-not #'kind-entry-p core)))
    (flet ((holds-p (rows)
             (store-satisfiable-p (kind-store) (append (mapcar #'car kinds) (mapcar #'car rows)))))
      (and rows
           (equal core (append rows kinds))
           (not (holds-p rows))
           (loop for row in rows always (holds-p (remove row rows)))))))

(deftest why-not-lists-the-kinds-of-a-core-after-its-rows
  (let* ((program (kind-program '((rule (ok ?w) :- (window ?w ?lo ?hi)
                                   (:where (:integer ?t) (>= (* 2 ?t) ?lo) (<= (* 2 ?t) ?hi))))
                                '((window a 1 1) (window b 1 4))))
         (reason (first (why-not-reasons (why-not program '(ok a)))))
         (core (reason-core reason)))
    (ok (eq t (holds-p program '(ok b))))
    (ok (null (why-not program '(ok b))))
    (ok (eq (reason-kind reason) :constraints))
    ;; 2t >= 1 and 2t <= 1 hold together at t = 1/2: the core is one because t is an integer
    (ok (equal core '(((>= (* 2 ?t) 1) :rule 1) ((<= (* 2 ?t) 1) :rule 2) ((:integer ?t) :rule 0))))
    (ok (core-irreducible-given-kinds-p core))))

(deftest why-not-lists-the-kind-a-premise-declares
  (let* ((program (kind-program '((rule (slot ?t) :- (window ?lo ?hi)
                                   (:where (:integer ?t) (>= ?t ?lo) (<= ?t ?hi)))
                                  (rule (half ?j) :- (tag ?j) (slot ?a) (:where (= (* 2 ?a) 5))))
                                '((window 1 4) (tag x))))
         (reason (first (why-not-reasons (why-not program '(half x)))))
         (core (reason-core reason)))
    (ok (null (holds-p program '(half x))))
    (ok (eq (reason-kind reason) :constraints))
    ;; a = 5/2 is in 1..4: no bound of the slot is part of the reason, its kind is
    (ok (= 2 (length core)))
    (ok (equal (first core) '((= (* 2 ?a) 5) :rule 0)))
    (ok (equal (subseq (second core) 0 3) '((:integer ?a) :premise 1)))
    (ok (constrained-fact= (fourth (second core)) (fact '(slot ?t) '(:integer ?t) '(>= ?t 1) '(<= ?t 4))))
    (ok (core-irreducible-given-kinds-p core))))

;;; Covering, and the cost of a join of integer facts

(deftest a-derived-integer-fact-that-a-fact-covers-is-dropped
  ;; the integers of [1/2, 9/2] are those of [1, 4]: one fact, whichever is derived first
  (let ((program (kind-program '((rule (slot ?t) :- (window ?lo ?hi)
                                  (:where (:integer ?t) (>= ?t ?lo) (<= ?t ?hi))))
                               '((window 1 4) (window 1/2 9/2) (window 2 3) (window 5/2 7/2)))))
    (ok (same-facts-p (program-facts program :relation 'slot)
                      (list (fact '(slot ?t) '(:integer ?t) '(>= ?t 1) '(<= ?t 4)))))))

(deftest an-integer-fact-does-not-cover-a-real-one
  ;; and a real fact covers the integer one inside it
  (let ((program (kind-program '((rule (p ?x) :- (iv ?lo ?hi) (:where (>= ?x ?lo) (<= ?x ?hi)))
                                 (rule (p ?x) :- (window ?lo ?hi) (:where (:integer ?x) (>= ?x ?lo) (<= ?x ?hi))))
                               '((iv 2 3) (window 0 5) (window 2 3)))))
    (ok (same-facts-p (program-facts program :relation 'p)
                      (list (fact '(p ?x) '(>= ?x 2) '(<= ?x 3))
                            (fact '(p ?x) '(:integer ?x) '(>= ?x 0) '(<= ?x 5)))))
    (ok (eq t (holds-p program '(p 5/2))))
    (ok (null (holds-p program '(p 7/2))))
    (ok (eq t (holds-p program '(p 4))))))

(deftest the-bounds-of-integer-facts-cut-the-questions-of-a-join
  ;; 12 slots of one integer each side of a gap: every pair of different slots is cut by the bounds the
  ;; canonical form wrote, as in 0.2.0 for real facts, without a question to the store. Measured on the
  ;; contract's prototype with backend 0.2.0: 252 questions. The 132 pairs that do not meet would each cost at
  ;; least one more.
  (let* ((store (make-counting-store :inner (kind-store)))
         (program (make-program :backend *backend* :store store
                                :rules '((rule (slot ?t) :- (window ?lo ?hi)
                                               (:where (:integer ?t) (>= (* 2 ?t) ?lo) (<= (* 2 ?t) ?hi)))
                                         (rule (meet ?a ?b) :- (slot ?a) (slot ?b) (:where (= ?a ?b))))
                                :facts (loop for i from 0 below 12
                                             collect (list 'window (+ 1 (* 20 i)) (+ 9 (* 20 i)))))))
    (ok (= 12 (length (program-facts program :relation 'slot))))
    (ok (= 12 (length (program-facts program :relation 'meet))))
    (ok (<= (counting-store-calls store) 320))))

;;; The zero-one backend: the same answers, and every 0-1 search goes to it

(defparameter *choice-rules*
  '((rule (pick ?i ?b) :- (item ?i) (:where (:boolean ?b)))
    (rule (cover ?i ?j ?b ?c) :- (pick ?i ?b) (pick ?j ?c) (before ?i ?j) (:where (>= (+ ?b ?c) 1)))
    (rule (alone ?i ?j ?b) :- (cover ?i ?j ?b ?c) (:where (<= (+ ?b ?c) 1))))
  "Every variable of every question is a Boolean.")

(defparameter *choice-facts* '((item a) (item b) (item c) (before a b) (before b c)))

(deftest a-zero-one-program-sends-every-integer-search-to-the-zero-one-backend
  (let* ((exact (make-counting-backend))
         (zero-one (make-counting-backend (make-instance 'optimize-protocol/sat:sat-bridge-backend)))
         (program (make-program :backend *backend* :rules *choice-rules* :facts *choice-facts*
                                :store (kind-store :backend exact :zero-one-backend zero-one)))
         (plain-exact (make-counting-backend))
         (plain (make-program :backend *backend* :rules *choice-rules* :facts *choice-facts*
                              :store (kind-store :backend plain-exact))))
    (ok (eq (program-complete-p program) t))
    (ok (zerop (counting-backend-integer-searches exact)))
    (ok (plusp (counting-backend-integer-searches zero-one)))
    ;; nothing but integer searches goes to it
    (ok (zerop (counting-backend-other-questions zero-one)))
    ;; without one, branch and bound is asked
    (ok (plusp (counting-backend-integer-searches plain-exact)))
    ;; and the model is the same
    (ok (equal (fact-forms (program-facts program)) (fact-forms (program-facts plain))))
    (ok (= 3 (length (program-facts program :relation 'pick))))
    (ok (null (model-defects program
                             (oracle-holds '((rule (pick ?i ?b) :- (item ?i) (bit ?b))
                                             (rule (cover ?i ?j ?b ?c) :- (pick ?i ?b) (pick ?j ?c) (before ?i ?j)
                                              (sum ?b ?c ?s) (>= ?s 1))
                                             (rule (alone ?i ?j ?b) :- (cover ?i ?j ?b ?c) (sum ?b ?c ?s) (<= ?s 1)))
                                           (append *choice-facts* '((bit 0) (bit 1)) (sum-facts 0 1)))
                             (append (grid-atoms 'pick '(a b c) '(0 1/2 1 2))
                                     (grid-atoms 'cover '(a b) '(b c) '(0 1/2 1) '(0 1))
                                     (grid-atoms 'alone '(a b) '(b c) '(0 1/2 1)))
                             '(0 1/2 1 2))))))

(deftest a-question-that-is-not-zero-one-goes-to-branch-and-bound
  ;; an integer slot beside the Boolean: the store has a zero-one backend and does not ask it
  (let* ((exact (make-counting-backend))
         (zero-one (make-counting-backend (make-instance 'optimize-protocol/sat:sat-bridge-backend)))
         (program (make-program :backend *backend* :rules *schedule-rules* :facts '((job a 0 6))
                                :store (kind-store :backend exact :zero-one-backend zero-one))))
    (ok (eq t (holds-p program '(runs a 1 3))))
    (ok (plusp (counting-backend-integer-searches exact)))
    (ok (zerop (counting-backend-integer-searches zero-one)))))

;;; Generated programs

(defparameter *generated-windows*
  '((iv 1 9) (iv 3 4) (iv 5/2 13/2) (iv 0 1) (iv 7 7) (iv 4 11) (iv 1/2 3/2) (iv 9 10))
  "Windows with integer and half-integer ends.")

(defun generated-kind-program (seed)
  "Rules, their grounded version, base facts and the facts of the grounded version, picked by SEED: integer
slots whose multiple is in a window, pairs of slots a gap apart, a Boolean that may be 1 from a threshold on, the
slots chosen, and the slots shifted."
  (let* ((random (make-random seed))
         (scale (+ 1 (funcall random 3)))
         (gap (funcall random 3))
         (threshold (+ 2 (funcall random 4)))
         (shift (+ 1 (funcall random 2)))
         (windows (take random *generated-windows* (+ 2 (funcall random 2)))))
    (values `((rule (slot ?t) :- (iv ?lo ?hi)
               (:where (:integer ?t) (>= (* ,scale ?t) ?lo) (<= (* ,scale ?t) ?hi)))
              (rule (pair ?a ?b) :- (slot ?a) (slot ?b) (:where (<= (+ ?a ,gap) ?b)))
              (rule (pick ?t ?b) :- (slot ?t) (:where (:boolean ?b) (<= (* ,threshold ?b) ?t)))
              (rule (chosen ?t) :- (pick ?t 1))
              (rule (shifted ?u) :- (slot ?t) (:where (:integer ?u) (= ?u (+ ?t ,shift)))))
            `((rule (slot ?t) :- (iv ?lo ?hi) (num ?t) (scaled ?t ?p) (>= ?p ?lo) (<= ?p ?hi))
              (rule (pair ?a ?b) :- (slot ?a) (slot ?b) (sum ?a ,gap ?c) (<= ?c ?b))
              (rule (pick ?t ?b) :- (slot ?t) (level ?b ?p) (<= ?p ?t))
              (rule (chosen ?t) :- (pick ?t 1))
              (rule (shifted ?u) :- (slot ?t) (sum ?t ,shift ?u)))
            windows
            (append windows (number-facts 0 13) (sum-facts 0 13)
                    (loop for i from 0 to 13 collect (list 'scaled i (* scale i)))
                    (list (list 'level 0 0) (list 'level 1 threshold))))))

(defun generated-kind-atoms ()
  (append (grid-atoms 'slot (half-grid 0 12))
          (grid-atoms 'pair (numbers 0 11) '(0 1 2 5 8 11))
          (grid-atoms 'pair '(1/2 3/2 5/2) '(2 7/2 9))
          (grid-atoms 'pick (numbers 0 11) '(0 1/2 1 2))
          (grid-atoms 'chosen (half-grid 0 12))
          (grid-atoms 'shifted (half-grid 0 13))))

(deftest-parametrize generated-programs-with-kinds-agree-with-the-oracle
    ((seed) :rows (seeds 1 12))
  (multiple-value-bind (rules grounded facts grounded-facts) (generated-kind-program seed)
    (let ((program (kind-program rules facts :zero-one (evenp seed))))
      (ok (eq (program-complete-p program) t))
      (ok (null (model-defects program (oracle-holds grounded grounded-facts) (generated-kind-atoms)
                               (half-grid 0 13)))))))

(deftest-parametrize generated-programs-with-kinds-have-one-model-on-both-stores
    ((seed) :rows (seeds 13 20))
  (multiple-value-bind (rules grounded facts) (generated-kind-program seed)
    (declare (ignore grounded))
    (let ((exact (kind-program rules facts))
          (zero-one (kind-program rules facts :zero-one t)))
      (ok (program-facts exact :relation 'slot))
      (ok (equal (fact-forms (program-facts exact)) (fact-forms (program-facts zero-one))))
      (ok (equal (fact-forms (query exact '(pick ?t ?b) :where '((>= ?b 1/2))))
                 (fact-forms (query zero-one '(pick ?t ?b) :where '((>= ?b 1/2))))))
      ;; and after a write: the delta is the same
      (let ((write (first (set-difference *generated-windows* facts :test #'equal))))
        (ok (equal (delta-form (update exact :assert (list write)))
                   (delta-form (update zero-one :assert (list write)))))
        (ok (equal (fact-forms (program-facts exact)) (fact-forms (program-facts zero-one))))))))

;;; Writes: the CL1 oracle on programs with kinds

(defparameter *kind-interval-rules*
  '((rule (in ?x) :- (iv ?x))
    (rule (slot ?t) :- (iv ?t) (:where (:integer ?t)))
    (rule (shifted ?y) :- (slot ?x) (off ?d) (:where (:integer ?y) (= ?y (+ ?x ?d))))
    (rule (pair ?x ?y) :- (slot ?x) (slot ?y) (:where (<= (+ ?x 1) ?y)))
    (rule (on ?k ?b) :- (mark ?k ?v) (:where (:boolean ?b) (<= (* 5 ?b) ?v)))
    (rule (hit ?k) :- (on ?k 1))
    (rule (miss ?k) :- (mark ?k ?v) (not (hit ?k))))
  "Real intervals as base facts; their integer points, which cover each other in other ways than the intervals
do; a shift by a number that may not be an integer; a join; a Boolean and a negation above it.")

(defparameter *kind-interval-pool*
  (list (band 'iv 0 10) (band 'iv 2 5) (band 'iv 1/2 9/2) (band 'iv 9 14) (band 'iv 9/4 11/4) (band 'iv 1 4)
        '(iv 3) '(iv 5/2) '(iv 12)
        '(mark a 1) '(mark b 6) '(mark c 13) '(off 1) '(off -2) '(off 1/2)))

(deftest writes-on-integer-points-of-intervals
  ;; [1/2, 9/2] and [1, 4] have the same slots: retracting one of the two changes nothing above, retracting
  ;; both does; an interval with no integer gives no slot
  (ok (null (run-writes *kind-interval-rules*
                        (list (band 'iv 1/2 9/2) (band 'iv 9/4 11/4) '(off 1) '(mark b 6))
                        (list (list :assert (band 'iv 1 4))
                              (list :retract (band 'iv 1/2 9/2))
                              (list :update (list '(off 1/2) '(mark a 1)) (list '(off 1)))
                              (list :retract (band 'iv 1 4))
                              (list :update (list (band 'iv 2 5) '(iv 5/2) '(off -2)) (list '(mark b 6))))))))

(deftest-parametrize generated-writes-on-programs-with-kinds
    ((seed) :rows (seeds 1 16))
  (ok (null (generated-defects seed *kind-interval-rules* *kind-interval-pool* 5))))

(deftest-parametrize generated-writes-on-a-schedule
    ((seed) :rows (seeds 1 8))
  (ok (null (generated-defects seed *schedule-rules*
                               '((job a 0 6) (job b 2 7) (job c 1 4) (job a 1 9) (job b 0 4) (job d 3 8))
                               3))))
