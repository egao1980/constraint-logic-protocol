(in-package #:constraint-logic-protocol/conformance)

;;; Proofs and why-nots.

(defun check-proof (program proof)
  "True when PROOF and every proof below it is well formed for PROGRAM: see the body for what that is."
  (let ((rule (proof-rule proof))
        (f (proof-fact proof)))
    (and (typep f 'constrained-fact)
         ;; what is proved, or a fact that covers it, is in the model
         (covered-by-model-p program f)
         (if (null rule)
             ;; a base fact: it is one of the program's, and the step added its own constraints
             (and (member f (program-base-facts program) :test #'constrained-fact=)
                  (null (proof-premises proof))
                  (null (proof-bindings proof))
                  (null (proof-negated proof))
                  (null (proof-builtins proof))
                  (equal (proof-constraints proof) (constrained-fact-constraints f)))
             (let ((atoms (positive-atoms rule))
                   (variables (rule-variables rule)))
               (and (member rule (program-rules program) :test #'eq)
                    ;; one premise per positive body atom, in body order
                    (= (length (proof-premises proof)) (length atoms))
                    (every (lambda (atom premise)
                             (eq (first atom) (first (constrained-fact-pattern (proof-fact premise)))))
                           atoms (proof-premises proof))
                    ;; the bindings: variables of the rule, in its order, to constants
                    (every (lambda (binding)
                             (and (member (car binding) variables)
                                  (null (lp:atom-variables (list 'value (cdr binding))))))
                           (proof-bindings proof))
                    (equal (mapcar #'car (proof-bindings proof))
                           (remove-if-not (lambda (v) (assoc v (proof-bindings proof))) variables))
                    ;; the constraints this step added are the rule's under the bindings
                    (equal (proof-constraints proof)
                           (substitute-terms (proof-bindings proof) (rule-constraints rule)))
                    ;; the negated atoms are ground and absent, the built-ins ground
                    (every (lambda (atom)
                             (and (null (lp:atom-variables atom)) (not (holds-p program atom))))
                           (proof-negated proof))
                    (= (length (proof-negated proof))
                       (count-if (lambda (literal) (eq (first literal) 'not)) (rule-body rule)))
                    (every (lambda (builtin) (null (lp:atom-variables builtin))) (proof-builtins proof))
                    (= (length (proof-builtins proof))
                       (count-if #'lp:builtin-literal-p (rule-body rule)))
                    ;; the constraints of the step and of its premises give the fact
                    (multiple-value-bind (derived status) (step-fact proof)
                      (and (eq status :fact) (constrained-fact= derived f)))
                    (every (lambda (premise) (check-proof program premise)) (proof-premises proof))))))))

(defun every-fact-has-a-proof-p (program)
  (every (lambda (f)
           (let ((proof (explain program f)))
             (and (typep proof 'proof)
                  (constrained-fact= (proof-fact proof) f)
                  (check-proof program proof)
                  ;; the summaries
                  (every (lambda (base) (member base (program-base-facts program) :test #'constrained-fact=))
                         (proof-base-facts proof))
                  (sorted-p (proof-base-facts proof))
                  (every (lambda (rule) (member rule (program-rules program) :test #'eq))
                         (proof-rules proof))
                  (eq (first (proof-rules proof)) (proof-rule proof)))))
         (program-facts program)))

(deftest every-fact-of-a-model-has-a-proof
  (dolist (program (models))
    (ok (every-fact-has-a-proof-p program)))
  (ok (every-fact-has-a-proof-p
       (program :rules (append *closure-rules*
                               '((rule (unreached ?x) :- (node ?x) (not (path 1 ?x)))
                                 (rule (up ?x ?y) :- (edge ?x ?y) (< ?x ?y) (/= ?y 4))))
                :facts *graph-facts*)))
  (ok (every-fact-has-a-proof-p
       (program :rules '((rule (band ?k ?x ?y) :- (limit ?k) (:where (>= ?x 0) (>= ?y 0) (<= (+ ?x ?y) ?k)))
                         (rule (diagonal ?k ?x) :- (band ?k ?x ?x))
                         (rule (strip ?k ?y) :- (band ?k ?x ?y) (:where (>= ?x 2)))
                         (rule (at ?k ?y) :- (band ?k 1 ?y) (limit ?y))
                         (rule (double ?k ?d) :- (limit ?k) (:where (= ?d (* 2 ?k))))
                         (rule (outside ?k ?p) :- (limit ?k) (point ?p) (not (diagonal ?k ?p)) (>= ?p 1)))
                :facts '((limit 3) (limit 5) (point 0) (point 1) (point 2) (point 3) (point 4))))))

(deftest proofs-of-a-stopped-program
  ;; every fact of an incomplete program has its proof too
  (let ((program (with-budget-handler () (program :rules *reach-rules* :facts *reach-facts* :budget 2))))
    (ok (null (program-complete-p program)))
    (ok (every-fact-has-a-proof-p program))))

(deftest the-proof-of-a-panel
  (let* ((program (panels))
         (proof (explain program '(fits nav left 250))))
    (ok (typep proof 'proof))
    ;; the proof is of the fact of the model that covers the atom
    (ok (constrained-fact= (proof-fact proof) (fact '(fits nav left ?w) '(>= ?w 200) '(<= ?w 320))))
    (ok (eq (proof-rule proof) (first (program-rules program))))
    (ok (equal (proof-bindings proof) '((?panel . nav) (?slot . left) (?lo . 200) (?hi . 320))))
    (ok (equal (proof-constraints proof) '((<= 200 ?w) (<= ?w 320))))
    (ok (equal (mapcar (lambda (premise) (fact-form (proof-fact premise))) (proof-premises proof))
               '(((min-width nav 200)) ((slot-width left 320)))))
    (ok (every (lambda (premise) (null (proof-rule premise))) (proof-premises proof)))
    (ok (null (proof-negated proof)))
    (ok (null (proof-builtins proof)))
    (ok (equal (fact-forms (proof-base-facts proof)) '(((min-width nav 200)) ((slot-width left 320)))))
    (ok (equal (proof-rules proof) (list (first (program-rules program)))))))

(deftest the-proof-of-a-fact-over-constrained-premises
  ;; main fits right only, so there is one derivation
  (let* ((program (panels))
         (proof (explain program '(side-by-side main main big))))
    (ok (equal (fact-form (proof-fact proof)) '((side-by-side main main big))))
    (ok (eq (proof-rule proof) (second (program-rules program))))
    ;; ?wa and ?wb are the premises' constraint variables: they are bound to no constant
    (ok (equal (proof-bindings proof)
               '((?a . main) (?b . main) (?window . big) (?s1 . right) (?s2 . right) (?total . 1200))))
    (ok (equal (proof-constraints proof) '((<= (+ ?wa ?wb 8) 1200))))
    (ok (equal (mapcar (lambda (premise) (first (constrained-fact-pattern (proof-fact premise))))
                       (proof-premises proof))
               '(fits fits window-width)))
    (let ((main-right (fact '(fits main right ?w) '(>= ?w 400) '(<= ?w 900))))
      (ok (constrained-fact= (proof-fact (first (proof-premises proof))) main-right))
      (ok (constrained-fact= (proof-fact (second (proof-premises proof))) main-right)))
    (ok (equal (fact-form (proof-fact (third (proof-premises proof)))) '((window-width big 1200))))
    ;; the summaries: the root's rule first; each base fact once
    (ok (equal (proof-rules proof) (list (second (program-rules program)) (first (program-rules program)))))
    (ok (equal (fact-forms (proof-base-facts proof))
               '(((min-width main 400)) ((slot-width right 900)) ((window-width big 1200)))))))

(deftest proofs-list-the-negated-atoms-and-the-built-ins
  (let* ((program (program :rules '((rule (free ?x) :- (candidate ?x) (not (taken ?x)) (>= ?x 3) (/= ?x 12))
                                    (rule (taken ?x) :- (range ?lo ?hi) (:where (<= ?lo ?x) (<= ?x ?hi))))
                           :facts '((range 5 9) (candidate 1) (candidate 4) (candidate 7) (candidate 12))))
         (proof (explain program '(free 4))))
    (ok (equal (patterns program 'free) '((free 4))))
    (ok (equal (proof-negated proof) '((taken 4))))
    (ok (equal (proof-builtins proof) '((>= 4 3) (/= 4 12))))
    (ok (equal (proof-bindings proof) '((?x . 4))))
    (ok (null (proof-constraints proof)))
    (ok (check-proof program proof))))

(deftest explain-takes-atoms-and-constrained-facts
  (let ((program (panels)))
    (ok (typep (explain program (fact '(fits nav left ?v) '(>= ?v 250) '(<= ?v 300))) 'proof))
    (ok (typep (explain program (fact '(side-by-side nav nav small))) 'proof))
    ;; a constrained fact that no fact of the model covers
    (ok (null (explain program (fact '(fits nav left ?v) '(>= ?v 250) '(<= ?v 400)))))
    (ok (null (explain program (fact '(fits main left ?v) '(>= ?v 400)))))
    ;; a ground atom that does not hold
    (ok (typep (explain program '(fits nav left 150)) 'why-not))
    (ok (typep (explain program '(nothing 1)) 'why-not))))

;;; Why not

(defun reasons (program atom)
  "The reasons of WHY-NOT as (kind literal index); :holds when the atom holds."
  (let ((answer (why-not program atom)))
    (if (null answer)
        :holds
        (mapcar (lambda (r) (list (reason-kind r) (reason-literal r) (reason-index r)))
                (why-not-reasons answer)))))

(defun core-holds-p (core)
  (store-satisfiable-p (exact-store) (mapcar #'car core)))

(defun irreducible-core-p (core)
  "The constraints of CORE cannot hold together and can with any one left out."
  (and core
       (not (core-holds-p core))
       (loop for entry in core always (core-holds-p (remove entry core)))))

(defun core-entry (core constraint)
  (find constraint core :key #'car :test #'equal))

(deftest why-not-is-nil-for-an-atom-that-holds
  (let ((program (panels)))
    (ok (null (why-not program '(fits nav left 250))))
    (ok (null (why-not program '(side-by-side nav nav small))))
    (ok (null (why-not program '(min-width nav 200))))))

(deftest why-not-names-the-literal-nothing-gets-past
  (let ((program (panels)))
    (let ((answer (why-not program '(fits nav top 250))))
      (ok (typep answer 'why-not))
      (ok (equal (why-not-fact answer) '(fits nav top 250)))
      (ok (= 1 (length (why-not-reasons answer))))
      (ok (eq (reason-rule (first (why-not-reasons answer))) (first (program-rules program))))
      (ok (null (reason-core (first (why-not-reasons answer))))))
    ;; nav has a width, top is no slot: the literal at index 1
    (ok (equal (reasons program '(fits nav top 250)) '((:no-match (slot-width ?slot ?hi) 1))))
    (ok (equal (reasons program '(fits ghost left 250)) '((:no-match (min-width ?panel ?lo) 0))))
    (ok (equal (reasons program '(side-by-side nav nav huge)) '((:no-match (window-width ?window ?total) 2))))
    (ok (equal (reasons program '(side-by-side ghost nav big)) '((:no-match (fits ?a ?s1 ?wa) 0))))))

(deftest why-not-reports-the-furthest-literal
  (let ((program (program :rules '((rule (r ?x) :- (a ?x ?y) (b ?y) (c ?y)))
                          :facts '((a 1 2) (a 1 3) (a 2 4) (b 3) (c 9)))))
    ;; ?y = 2 stops at (b ?y), ?y = 3 gets past it and stops at (c ?y)
    (ok (equal (reasons program '(r 1)) '((:no-match (c ?y) 2))))
    (ok (equal (reasons program '(r 2)) '((:no-match (b ?y) 1))))
    (ok (equal (reasons program '(r 3)) '((:no-match (a ?x ?y) 0))))))

(deftest why-not-negation-and-built-ins
  (let ((program (program :rules '((rule (free ?x) :- (candidate ?x) (not (taken ?x)))
                                   (rule (taken ?x) :- (range ?lo ?hi) (:where (<= ?lo ?x) (<= ?x ?hi)))
                                   (rule (big ?x) :- (size ?x) (>= ?x 3)))
                          :facts '((range 5 9) (candidate 1) (candidate 7) (size 1) (size 5)))))
    (ok (equal (reasons program '(free 7)) '((:negation (not (taken ?x)) 1))))
    (ok (equal (reasons program '(free 8)) '((:no-match (candidate ?x) 0))))
    (ok (eq (reasons program '(free 1)) :holds))
    (ok (equal (reasons program '(big 1)) '((:builtin (>= ?x 3) 1))))
    (ok (equal (reasons program '(big 2)) '((:no-match (size ?x) 0))))
    (ok (eq (reasons program '(big 5)) :holds))))

(deftest why-not-has-one-reason-per-rule-whose-head-agrees
  (let* ((program (program :rules '((rule (class low ?x) :- (val ?x) (<= ?x 3))
                                    (rule (class high ?x) :- (val ?x) (>= ?x 7))
                                    (rule (class high ?x) :- (special ?x))
                                    (rule (class ?c ?c) :- (named ?c)))
                           :facts '((val 5) (val 9) (special 4))))
         (answer (why-not program '(class high 5))))
    ;; the first rule's head has low where the atom has high; the last needs both arguments equal
    (ok (equal (mapcar #'reason-rule (why-not-reasons answer))
               (list (second (program-rules program)) (third (program-rules program)))))
    (ok (equal (reasons program '(class high 5)) '((:builtin (>= ?x 7) 1) (:no-match (special ?x) 0))))
    (ok (equal (reasons program '(class 6 6)) '((:no-match (named ?c) 0))))
    (ok (eq (reasons program '(class high 9)) :holds))))

(deftest why-not-of-an-atom-no-rule-derives-has-no-reasons
  (let ((program (panels)))
    (let ((answer (why-not program '(unknown 1))))
      (ok (typep answer 'why-not))
      (ok (equal (why-not-fact answer) '(unknown 1)))
      (ok (null (why-not-reasons answer))))
    ;; a relation of base facts only
    (let ((answer (why-not program '(min-width nav 300))))
      (ok (typep answer 'why-not))
      (ok (null (why-not-reasons answer))))))

(deftest why-not-constraints-with-a-core-of-the-rules-constraints
  (let* ((program (panels))
         (answer (why-not program '(fits nav left 400)))
         (reason (first (why-not-reasons answer))))
    (ok (= 1 (length (why-not-reasons answer))))
    (ok (eq (reason-kind reason) :constraints))
    (ok (eq (reason-rule reason) (first (program-rules program))))
    ;; every literal has a choice; 200 <= 400 holds, 400 <= 320 does not. The variables the atom and the
    ;; chosen facts bind are replaced by their constants.
    (ok (equal (reason-core reason) '(((<= 400 320) :rule 1))))
    (ok (irreducible-core-p (reason-core reason))))
  (let* ((program (panels))
         (reason (first (why-not-reasons (why-not program '(fits main left 350))))))
    ;; 400 <= 350 and 350 <= 320: one of the two alone cannot hold, and a core is irreducible
    (ok (eq (reason-kind reason) :constraints))
    (ok (= 1 (length (reason-core reason))))
    (ok (member (first (reason-core reason)) '(((<= 400 350) :rule 0) ((<= 350 320) :rule 1)) :test #'equal))))

(deftest why-not-constraints-with-a-core-over-premises
  (let* ((program (panels))
         (answer (why-not program '(side-by-side main main small)))
         (reason (first (why-not-reasons answer)))
         (core (reason-core reason)))
    (ok (eq (reason-kind reason) :constraints))
    (ok (eq (reason-rule reason) (second (program-rules program))))
    ;; two panels of at least 400 and a gap of 8 in 500: the sum and the two lower bounds. A premise's
    ;; constraint is written over the rule's variables.
    (ok (= 3 (length core)))
    (ok (irreducible-core-p core))
    (ok (equal (cdr (core-entry core '(<= (+ ?wa ?wb 8) 500))) '(:rule 0)))
    (let ((first-premise (core-entry core '(>= ?wa 400)))
          (second-premise (core-entry core '(>= ?wb 400)))
          (main-right (fact '(fits main right ?w) '(>= ?w 400) '(<= ?w 900))))
      (ok (and first-premise second-premise))
      (ok (equal (subseq first-premise 1 3) '(:premise 0)))
      (ok (equal (subseq second-premise 1 3) '(:premise 1)))
      (ok (= 4 (length first-premise)))
      (ok (constrained-fact= (fourth first-premise) main-right))
      (ok (constrained-fact= (fourth second-premise) main-right))
      ;; the fact is a fact of the model
      (ok (member (fourth first-premise) (program-facts program) :test #'constrained-fact=)))))

(deftest why-not-cores-are-irreducible
  (let ((program (program :rules '((rule (plan ?a ?b ?c) :-
                                    (need a ?la) (need b ?lb) (need c ?lc) (room ?total)
                                    (:where (>= ?a ?la) (>= ?b ?lb) (>= ?c ?lc) (>= ?a 0) (<= ?c 1000)
                                     (<= (+ ?a ?b ?c) ?total)))
                                   (rule (meet ?t) :- (window ?p ?lo ?hi) (window ?q ?lo2 ?hi2) (/= ?p ?q)
                                    (:where (>= ?t ?lo) (<= ?t ?hi) (>= ?t ?lo2) (<= ?t ?hi2))))
                          :facts '((need a 10) (need b 20) (need c 30) (room 100)
                                   (window x 1 5) (window y 7 9)))))
    (dolist (atom '((plan 50 40 30) (plan 5 20 30) (plan 10 20 2000) (meet 6) (meet 3) (meet 100)))
      (let ((answer (why-not program atom)))
        (ok (typep answer 'why-not))
        (ok (every (lambda (r)
                     (and (eq (reason-kind r) :constraints)
                          (irreducible-core-p (reason-core r))
                          (every (lambda (entry) (member (second entry) '(:rule :premise))) (reason-core r))))
                   (why-not-reasons answer)))
        (ok (= 1 (length (why-not-reasons answer))))))
    ;; 50 + 40 + 30 <= 100 alone, with every variable bound
    (ok (equal (reason-core (first (why-not-reasons (why-not program '(plan 50 40 30)))))
               '(((<= (+ 50 40 30) 100) :rule 5))))
    (ok (equal (reason-core (first (why-not-reasons (why-not program '(plan 5 20 30)))))
               '(((>= 5 10) :rule 0))))
    (ok (eq t (holds-p program '(plan 10 20 30))))
    (ok (null (program-facts program :relation 'meet)))))
