(in-package #:constraint-logic-protocol)

;;; Proofs, why-nots and reasons: immutable data.

(defstruct (proof (:constructor make-proof (&key fact rule premises bindings constraints negated builtins))
                  (:copier nil)
                  (:predicate nil))
  "One step: the constrained FACT derived, the RULE (NIL for a base fact), the PREMISES (proofs, one per
positive body atom, in body order), the BINDINGS of the rule's variables to constants, the CONSTRAINTS this step
added, the ground atoms that had to be absent (NEGATED) and the ground BUILTINS that were true."
  (fact nil :read-only t)
  (rule nil :read-only t)
  (premises nil :read-only t)
  (bindings nil :read-only t)
  (constraints nil :read-only t)
  (negated nil :read-only t)
  (builtins nil :read-only t))

(defun proof-base-facts (proof)
  "The base facts at the leaves of PROOF, each once, sorted by CONSTRAINED-FACT<."
  (let ((facts '()))
    (labels ((walk (proof)
               (if (null (proof-rule proof))
                   (pushnew (proof-fact proof) facts :test #'constrained-fact=)
                   (mapc #'walk (proof-premises proof)))))
      (walk proof))
    (sort facts #'constrained-fact<)))

(defun proof-rules (proof)
  "The distinct rules (EQ) PROOF applies, in the order a depth-first walk first meets them, the root's first."
  (let ((rules '()))
    (labels ((walk (proof)
               (when (proof-rule proof)
                 (pushnew (proof-rule proof) rules :test #'eq))
               (mapc #'walk (proof-premises proof))))
      (walk proof))
    (nreverse rules)))

(defstruct (why-not (:constructor make-why-not (&key fact reasons))
                    (:copier nil)
                    (:predicate nil))
  "Why the ground atom FACT does not hold: one reason per rule whose head agrees with it, in rule order."
  (fact nil :read-only t)
  (reasons nil :read-only t))

(defstruct (reason (:constructor make-reason (&key rule kind literal index core))
                   (:copier nil)
                   (:predicate nil))
  "Why RULE does not derive an atom. KIND is :NO-MATCH, :NEGATION or :BUILTIN with the LITERAL and its INDEX in
RULE-BODY, or :CONSTRAINTS with the CORE, a list of (constraint . origin)."
  (rule nil :read-only t)
  (kind nil :read-only t)
  (literal nil :read-only t)
  (index nil :read-only t)
  (core nil :read-only t))
