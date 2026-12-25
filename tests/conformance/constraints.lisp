(in-package #:constraint-logic-protocol/conformance)

;;; Constrained programs: the model, agreement with the grounded plain-Datalog version on a grid of small
;;; integers, samples and bounds, and covering.

;;; Panels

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

(defun panels ()
  (program :rules *panel-rules* :facts *panel-facts*))

(deftest the-panels-model
  (let ((program (panels)))
    (ok (eq (program-complete-p program) t))
    (ok (equal (multiple-value-list (program-termination program)) '(:static nil)))
    (ok (eql (program-steps program) 0))
    ;; main does not fit left: 400 <= ?w <= 320 cannot hold
    (ok (same-facts-p (program-facts program :relation 'fits)
                      (list (fact '(fits nav left ?w) '(>= ?w 200) '(<= ?w 320))
                            (fact '(fits nav right ?w) '(>= ?w 200) '(<= ?w 900))
                            (fact '(fits main right ?w) '(>= ?w 400) '(<= ?w 900)))))
    ;; ?wa and ?wb are not in the head: they are eliminated, and what is left is ground
    (ok (equal (patterns program 'side-by-side)
               '((side-by-side main main big) (side-by-side main nav big) (side-by-side nav main big)
                 (side-by-side nav nav big) (side-by-side nav nav small))))
    (ok (= 14 (length (program-facts program))))
    (ok (sorted-p (program-facts program)))))

(deftest model-facts-are-canonical-and-named-by-the-head
  (let ((program (panels)))
    ;; the variable of a derived fact is the head's
    (ok (equal (fact-forms (program-facts program :relation 'fits))
               (fact-forms (sort (list (fact '(fits nav left ?w) '(>= ?w 200) '(<= ?w 320))
                                       (fact '(fits nav right ?w) '(>= ?w 200) '(<= ?w 900))
                                       (fact '(fits main right ?w) '(>= ?w 400) '(<= ?w 900)))
                                 #'constrained-fact<))))
    (ok (every (lambda (f)
                 (multiple-value-bind (again status)
                     (canonical-fact (constrained-fact-pattern f) (constrained-fact-constraints f)
                                     :store (exact-store))
                   (and (eq status :fact) (equal (fact-form again) (fact-form f)))))
               (program-facts program)))))

(deftest queries-on-the-panels
  (let ((program (panels)))
    (multiple-value-bind (answers complete-p) (query program '(fits nav left ?width))
      (ok (eq complete-p t))
      (ok (equal (fact-forms answers) '(((fits nav left ?width) (>= ?width 200) (<= ?width 320))))))
    (ok (same-facts-p (query program '(fits ?p ?s ?w) :where '((>= ?w 600)))
                      (list (fact '(fits nav right ?w) '(>= ?w 600) '(<= ?w 900))
                            (fact '(fits main right ?w) '(>= ?w 600) '(<= ?w 900)))))
    (ok (equal (fact-forms (query program '(fits ?p left ?w) :where '((>= (* 2 ?w) 640))))
               '(((fits nav left 320)))))
    (ok (null (query program '(fits main left ?w))))
    (ok (equal (fact-forms (query program '(side-by-side ?a ?a small))) '(((side-by-side nav nav small)))))
    (ok (eq t (holds-p program '(fits nav left 250))))
    (ok (eq t (holds-p program '(fits nav left 1279/4))))
    (ok (null (holds-p program '(fits nav left 150))))
    (ok (null (holds-p program '(fits main left 400))))
    (ok (eq t (holds-p program '(side-by-side nav main big))))
    (ok (null (holds-p program '(side-by-side nav main small))))))

(deftest a-constraint-computes-a-number
  ;; a variable fixed by its constraints is a number in the fact
  (let ((program (program :rules '((rule (double ?x ?y) :- (val ?x) (:where (= ?y (* 2 ?x))))
                                   (rule (total ?s) :- (val ?x) (val ?y) (< ?x ?y) (:where (= ?s (+ ?x ?y))))
                                   (rule (half ?x ?h) :- (double ?x ?y) (:where (= (* 4 ?h) ?y))))
                          :facts '((val 3) (val 5) (val 1.5)))))
    (ok (equal (patterns program 'double) '((double 3/2 3) (double 3 6) (double 5 10))))
    (ok (equal (patterns program 'total) '((total 9/2) (total 13/2) (total 8))))
    (ok (equal (patterns program 'half) '((half 3/2 3/4) (half 3 3/2) (half 5 5/2))))
    (ok (every #'constrained-fact-ground-p (program-facts program)))
    (ok (equal (multiple-value-list (program-termination program)) '(:static nil)))))

(deftest a-constraint-over-a-non-number-does-not-hold
  (let ((program (program :rules '((rule (double ?x ?y) :- (val ?x) (:where (= ?y (* 2 ?x))))
                                   (rule (wide ?p) :- (width ?p ?w) (:where (>= ?w 10))))
                          :facts '((val 3) (val three) (val "3") (val :three)
                                   (width a 12) (width b unknown) (width c 9)))))
    (ok (equal (patterns program 'double) '((double 3 6))))
    (ok (equal (patterns program 'wide) '((wide a))))
    (ok (eq (program-complete-p program) t))))

(deftest base-facts-with-variables
  ;; a variable of a base fact takes every number, or those its constraints allow
  (let ((program (program :rules '((rule (ok ?p ?x) :- (allowed ?p ?x) (limit ?x))
                                   (rule (some ?p) :- (allowed ?p ?x) (:where (>= ?x 8))))
                          :facts '((allowed any ?x)
                                   (:constrained (allowed low ?x) (<= ?x 5))
                                   (allowed one 7)
                                   (:constrained (limit ?v) (>= ?v 2) (<= ?v 9))))))
    (ok (same-facts-p (program-facts program :relation 'ok)
                      (list (fact '(ok any ?x) '(>= ?x 2) '(<= ?x 9))
                            (fact '(ok low ?x) '(>= ?x 2) '(<= ?x 5))
                            (fact '(ok one 7)))))
    (ok (equal (patterns program 'some) '((some any))))
    (ok (eq t (holds-p program '(allowed any 1000000))))
    (ok (null (holds-p program '(allowed any big))))
    (ok (eq t (holds-p program '(ok low 2))))
    (ok (null (holds-p program '(ok low 11/2))))))

(deftest a-body-atom-with-a-repeated-variable-makes-the-two-equal
  (let ((program (program :rules '((rule (diagonal ?x) :- (band ?x ?x))
                                   (rule (at-three ?y) :- (band 3 ?y)))
                          :facts '((:constrained (band ?x ?y) (>= ?x 0) (>= ?y 0) (<= (+ ?x ?y) 7))))))
    (ok (same-facts-p (program-facts program :relation 'diagonal)
                      (list (fact '(diagonal ?x) '(>= ?x 0) '(<= ?x 7/2)))))
    (ok (same-facts-p (program-facts program :relation 'at-three)
                      (list (fact '(at-three ?y) '(>= ?y 0) '(<= ?y 4)))))))

(deftest negation-over-a-constrained-relation
  ;; the negated atom is ground when it is tested: it must not be covered
  (let ((program (program :rules '((rule (free ?x) :- (candidate ?x) (not (taken ?x)))
                                   (rule (taken ?x) :- (range ?lo ?hi) (:where (<= ?lo ?x) (<= ?x ?hi))))
                          :facts '((range 5 9) (range 20 30)
                                   (candidate 1) (candidate 5) (candidate 7) (candidate 9) (candidate 19/2)
                                   (candidate 12) (candidate 25) (candidate a)))))
    (ok (equal (patterns program 'free) '((free 1) (free 19/2) (free 12) (free a))))
    (ok (equal (multiple-value-list (program-termination program)) '(:static nil)))
    (ok (eq (program-complete-p program) t))))

;;; Agreement with the grounded version on a grid of integers. The grounded version of a rule has (num ?v)
;;; for each constraint variable and built-ins, with a table of sums, for the constraints.

(defun grid-agrees (program holds atoms)
  "True when HOLDS-P of PROGRAM and the oracle HOLDS agree on every atom of ATOMS; else the atoms they
disagree on, as the second value."
  (let ((wrong (remove-if (lambda (atom) (eq (and (holds-p program atom) t) (funcall holds atom))) atoms)))
    (values (null wrong) wrong)))

(deftest the-small-panels-agree-with-their-grounded-version
  (let* ((facts '((min-width nav 2) (min-width main 4) (min-width odd wide)
                  (slot-width left 3) (slot-width right 9)
                  (window-width small 5) (window-width big 12)))
         (program (program :rules '((rule (fits ?panel ?slot ?w) :-
                                     (min-width ?panel ?lo) (slot-width ?slot ?hi)
                                     (:where (<= ?lo ?w) (<= ?w ?hi)))
                                    (rule (side-by-side ?a ?b ?window) :-
                                     (fits ?a ?s1 ?wa) (fits ?b ?s2 ?wb) (window-width ?window ?total)
                                     (:where (<= (+ ?wa ?wb 1) ?total))))
                           :facts facts))
         (holds (oracle-holds '((rule (fits ?panel ?slot ?w) :-
                                 (min-width ?panel ?lo) (slot-width ?slot ?hi) (num ?w)
                                 (<= ?lo ?w) (<= ?w ?hi))
                                (rule (side-by-side ?a ?b ?window) :-
                                 (fits ?a ?s1 ?wa) (fits ?b ?s2 ?wb) (window-width ?window ?total)
                                 (sum ?wa ?wb ?s) (sum ?s 1 ?s1plus) (<= ?s1plus ?total)))
                              (append facts (number-facts 0 12) (sum-facts 0 24))))
         (panels '(nav main odd)))
    (ok (grid-agrees program holds
                     (loop for p in panels
                           append (loop for s in '(left right)
                                        append (loop for w in (numbers 0 12) collect (list 'fits p s w))))))
    (ok (grid-agrees program holds
                     (loop for a in panels
                           append (loop for b in panels
                                        append (loop for w in '(small big) collect (list 'side-by-side a b w))))))
    ;; and the grid is not empty of either answer
    (ok (eq t (holds-p program '(fits nav left 3))))
    (ok (null (holds-p program '(fits nav left 4))))
    (ok (null (holds-p program '(fits odd right 5))))
    (ok (eq t (holds-p program '(side-by-side nav nav small))))
    (ok (null (holds-p program '(side-by-side nav main small))))))

(defparameter *reach-rules*
  '((rule (reach ?x ?t) :- (start ?x) (:where (>= ?t 0) (<= ?t 10)))
    (rule (reach ?y ?t) :- (reach ?x ?t0) (edge ?x ?y ?d) (:where (>= ?t (+ ?t0 ?d)) (<= ?t 10)))))

(defparameter *reach-facts*
  '((start a) (edge a b 3) (edge b a 2) (edge b c 4) (edge c d 5) (edge a e 9) (edge e f 1) (edge f a 1)))

(deftest reaching-under-a-deadline-agrees-with-its-grounded-version
  ;; recursive through an open position; subsumption ends it
  (let* ((program (program :rules *reach-rules* :facts *reach-facts* :budget 1000))
         (holds (oracle-holds '((rule (reach ?x ?t) :- (start ?x) (num ?t))
                                (rule (reach ?y ?t) :- (reach ?x ?t0) (edge ?x ?y ?d) (num ?t)
                                 (sum ?t0 ?d ?s) (<= ?s ?t)))
                              (append *reach-facts* (number-facts 0 10) (sum-facts 0 10)))))
    (ok (eq (program-complete-p program) t))
    (ok (equal (multiple-value-list (program-termination program)) '(:budget (reach))))
    (ok (grid-agrees program holds
                     (loop for node in '(a b c d e f g)
                           append (loop for time in (numbers 0 10) collect (list 'reach node time)))))
    (ok (same-facts-p (program-facts program :relation 'reach)
                      (list (fact '(reach a ?t) '(>= ?t 0) '(<= ?t 10))
                            (fact '(reach b ?t) '(>= ?t 3) '(<= ?t 10))
                            (fact '(reach c ?t) '(>= ?t 7) '(<= ?t 10))
                            (fact '(reach e ?t) '(>= ?t 9) '(<= ?t 10))
                            (fact '(reach f 10)))))
    ;; outside the integers too
    (ok (eq t (holds-p program '(reach b 7/2))))
    (ok (null (holds-p program '(reach b 5/2))))
    (ok (null (holds-p program '(reach a 21/2))))))

(deftest a-band-of-two-variables-agrees-with-its-grounded-version
  (let* ((facts '((limit 3) (limit 5) (point 0) (point 1) (point 2) (point 3) (point 4)))
         (program (program :rules '((rule (band ?k ?x ?y) :- (limit ?k)
                                     (:where (>= ?x 0) (>= ?y 0) (<= (+ ?x ?y) ?k)))
                                    (rule (diagonal ?k ?x) :- (band ?k ?x ?x))
                                    (rule (strip ?k ?y) :- (band ?k ?x ?y) (:where (>= ?x 2)))
                                    (rule (ordered ?x ?y) :- (band 5 ?x ?y) (:where (<= (+ ?x 1) ?y)))
                                    (rule (outside ?k ?p) :- (limit ?k) (point ?p) (not (diagonal ?k ?p))))
                           :facts facts))
         (holds (oracle-holds '((rule (band ?k ?x ?y) :- (limit ?k) (num ?x) (num ?y)
                                 (sum ?x ?y ?s) (<= ?s ?k))
                                (rule (diagonal ?k ?x) :- (band ?k ?x ?x))
                                (rule (strip ?k ?y) :- (band ?k ?x ?y) (>= ?x 2))
                                (rule (ordered ?x ?y) :- (band 5 ?x ?y) (sum ?x 1 ?s) (<= ?s ?y))
                                (rule (outside ?k ?p) :- (limit ?k) (point ?p) (not (diagonal ?k ?p))))
                              (append facts (number-facts 0 6) (sum-facts 0 6))))
         (grid (numbers 0 6)))
    (ok (eq (program-complete-p program) t))
    (ok (equal (multiple-value-list (program-termination program)) '(:static nil)))
    (ok (grid-agrees program holds
                     (loop for k in '(3 5 4)
                           append (loop for x in grid
                                        append (loop for y in grid collect (list 'band k x y))))))
    (ok (grid-agrees program holds
                     (loop for k in '(3 5 4)
                           append (loop for x in grid
                                        append (list (list 'diagonal k x) (list 'strip k x) (list 'outside k x))))))
    (ok (grid-agrees program holds
                     (loop for x in grid append (loop for y in grid collect (list 'ordered x y)))))
    (ok (same-facts-p (program-facts program :relation 'diagonal)
                      (list (fact '(diagonal 3 ?x) '(>= ?x 0) '(<= ?x 3/2))
                            (fact '(diagonal 5 ?x) '(>= ?x 0) '(<= ?x 5/2)))))
    (ok (same-facts-p (program-facts program :relation 'strip)
                      (list (fact '(strip 3 ?y) '(>= ?y 0) '(<= ?y 1))
                            (fact '(strip 5 ?y) '(>= ?y 0) '(<= ?y 3)))))
    (ok (equal (patterns program 'outside) '((outside 3 2) (outside 3 3) (outside 3 4) (outside 5 3) (outside 5 4))))))

;;; Samples and bounds

(defun models ()
  "Programs whose facts the generic checks below go over."
  (list (panels)
        (program :rules *reach-rules* :facts *reach-facts* :budget 1000)
        (program :rules '((rule (band ?k ?x ?y) :- (limit ?k) (:where (>= ?x 0) (>= ?y 0) (<= (+ ?x ?y) ?k)))
                          (rule (ordered ?x ?y) :- (band 5 ?x ?y) (:where (<= (+ ?x 1) ?y)))
                          (rule (above ?x) :- (limit ?k) (:where (>= ?x ?k))))
                 :facts '((limit 3) (limit 5) (:constrained (free ?u ?v) (<= ?u ?v))))))

(deftest samples-of-model-facts-hold
  (dolist (program (models))
    (ok (loop for f in (program-facts program)
              always (multiple-value-bind (atom status) (fact-sample f :store (exact-store))
                       (and (eq status :sample)
                            (equal (first atom) (first (constrained-fact-pattern f)))
                            (= (length atom) (length (constrained-fact-pattern f)))
                            (every (lambda (theirs mine) (if (member mine (constrained-fact-variables f))
                                                             (rationalp theirs)
                                                             (equal theirs mine)))
                                   (rest atom) (rest (constrained-fact-pattern f)))
                            (eq t (holds-p program atom))))))))

(defun one-variable-facts (program)
  (remove-if-not (lambda (f) (= 1 (length (constrained-fact-variables f)))) (program-facts program)))

(defun at (fact value)
  "The ground atom of a fact of one variable at VALUE."
  (subst value (first (constrained-fact-variables fact)) (constrained-fact-pattern fact)))

(deftest points-at-the-bounds-hold-and-points-just-outside-do-not
  (let ((checked 0))
    (dolist (program (models))
      (dolist (f (one-variable-facts program))
        (multiple-value-bind (lower upper status)
            (fact-bounds f (first (constrained-fact-variables f)) :store (exact-store))
          (ok (eq status :bounds))
          ;; no other fact of these models overlaps the neighbourhood of a bound
          (when lower
            (incf checked)
            (ok (eq t (holds-p program (at f lower))))
            (ok (null (holds-p program (at f (- lower 1/1000))))))
          (when upper
            (incf checked)
            (ok (eq t (holds-p program (at f upper))))
            (ok (null (holds-p program (at f (+ upper 1/1000))))))
          (when (and lower upper)
            (ok (eq t (holds-p program (at f (/ (+ lower upper) 2)))))))))
    (ok (>= checked 15))))

(deftest bounds-of-model-facts
  (let* ((program (panels))
         (nav-left (first (query program '(fits nav left ?w)))))
    (ok (equal (multiple-value-list (fact-bounds nav-left '?w :store (exact-store))) '(200 320 :bounds)))
    (ok (equal (multiple-value-list (fact-bounds nav-left '(- 1000 ?w) :store (exact-store))) '(680 800 :bounds)))))

;;; Covering

(deftest no-fact-of-a-model-covers-another
  (dolist (program (models))
    (ok (no-fact-covers-another-p program))
    (ok (sorted-p (program-facts program)))))

(deftest a-derived-fact-that-a-fact-covers-is-dropped
  ;; base facts and derived ones alike, whatever comes first
  (let ((program (program :rules '((rule (span ?x) :- (range ?lo ?hi) (:where (<= ?lo ?x) (<= ?x ?hi))))
                          :facts '((range 0 10) (range 2 5) (range 8 12) (range 0 10) (range 11 12) (span 3)
                                   (span 40) (:constrained (span ?x) (>= ?x 20) (<= ?x 30)) (range 22 28)))))
    (ok (same-facts-p (program-facts program :relation 'span)
                      (list (fact '(span ?x) '(>= ?x 0) '(<= ?x 10))
                            (fact '(span ?x) '(>= ?x 8) '(<= ?x 12))
                            (fact '(span ?x) '(>= ?x 20) '(<= ?x 30))
                            (fact '(span 40)))))
    (ok (no-fact-covers-another-p program))
    ;; the base facts are kept as given
    (ok (member (fact '(span 3)) (program-base-facts program) :test #'constrained-fact=))
    (ok (eq t (holds-p program '(span 3))))))

(deftest ground-facts-and-constrained-facts-cover-each-other
  (let ((program (program :rules '((rule (p ?x) :- (seed ?x))
                                   (rule (p ?x) :- (wide ?lo) (:where (>= ?x ?lo))))
                          :facts '((seed 1) (seed 7) (seed 9) (seed a) (wide 5)))))
    (ok (same-facts-p (program-facts program :relation 'p)
                      (list (fact '(p 1)) (fact '(p a)) (fact '(p ?x) '(>= ?x 5)))))))

(deftest subsumption-ends-a-recursion
  ;; each round derives what the model already covers
  (let ((signals '()))
    (let ((program (handler-bind ((constraint-logic-budget-exceeded
                                    (lambda (c) (push (constraint-logic-budget-exceeded-reason c) signals))))
                     (program :rules '((rule (r ?x) :- (r ?y) (:where (>= ?x ?y) (<= ?x 10))))
                              :facts '((r 0))
                              :budget 50))))
      (ok (null signals))
      (ok (eq (program-complete-p program) t))
      (ok (equal (multiple-value-list (program-termination program)) '(:budget (r))))
      (ok (same-facts-p (program-facts program) (list (fact '(r ?x) '(>= ?x 0) '(<= ?x 10)))))
      (ok (<= 1 (program-steps program) 50)))))

(deftest subsumption-ends-a-recursion-over-a-cycle
  (let* ((program (program :rules *reach-rules* :facts '((start a) (edge a b 3) (edge b a 2)) :budget 50)))
    (ok (eq (program-complete-p program) t))
    (ok (same-facts-p (program-facts program :relation 'reach)
                      (list (fact '(reach a ?t) '(>= ?t 0) '(<= ?t 10))
                            (fact '(reach b ?t) '(>= ?t 3) '(<= ?t 10)))))
    ;; every fact of the model was kept once
    (ok (<= 2 (program-steps program) 50))))
