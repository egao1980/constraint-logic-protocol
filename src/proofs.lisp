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

(setf (documentation 'make-proof 'function)
      "A proof step of FACT by RULE (NIL: a base fact) from PREMISES, with the BINDINGS, the CONSTRAINTS the step
added, the NEGATED atoms and the BUILTINS. For backends; nothing is checked."
      (documentation 'proof-fact 'function)
      "The constrained fact PROOF derives."
      (documentation 'proof-rule 'function)
      "The rule of the step PROOF, or NIL for a base fact."
      (documentation 'proof-premises 'function)
      "The premises of PROOF: proofs, one per positive body atom of its rule, in body order."
      (documentation 'proof-bindings 'function)
      "((variable . constant) ...): the variables of PROOF's rule that are bound to constants, in RULE-VARIABLES
order."
      (documentation 'proof-constraints 'function)
      "The constraints the step PROOF added: its rule's, with the bound variables replaced by their constants;
for a base fact, its own constraints."
      (documentation 'proof-negated 'function)
      "The ground atoms that had to be absent for the step PROOF."
      (documentation 'proof-builtins 'function)
      "The ground built-ins that were true for the step PROOF.")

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
  "Why RULE does not derive an atom. KIND is :NO-MATCH, :NEGATION or :BUILTIN with the LITERAL (as RULE-BODY
has it) and its INDEX in RULE-BODY: no choice of facts gets past that literal, the furthest any choice gets in
RULE-BODY positions; or :CONSTRAINTS with the CORE, a list of (constraint . origin): some choice satisfies
every literal and the constraints of every such choice cannot hold, the core being of the first; or
:INCOMPLETE, with no literal, index or core, on a program that is not complete: some choice satisfies every
literal and its constraints can hold, so the rule would derive the atom from what was derived, and the
evaluation stopped before it did."
  (rule nil :read-only t)
  (kind nil :read-only t)
  (literal nil :read-only t)
  (index nil :read-only t)
  (core nil :read-only t))

(setf (documentation 'make-why-not 'function)
      "The WHY-NOT of the ground atom FACT with REASONS, one per rule whose head agrees with it, in rule order.
For backends; nothing is checked."
      (documentation 'why-not-fact 'function)
      "The ground atom the WHY-NOT is about."
      (documentation 'why-not-reasons 'function)
      "The reasons of a WHY-NOT: one REASON per rule whose head agrees with the atom, in rule order."
      (documentation 'make-reason 'function)
      "A REASON why RULE does not derive an atom: KIND with LITERAL and INDEX, or :CONSTRAINTS with CORE. For
backends; nothing is checked."
      (documentation 'reason-rule 'function)
      "The rule REASON is about."
      (documentation 'reason-kind 'function)
      ":NO-MATCH, :NEGATION or :BUILTIN (no choice of facts gets past REASON-LITERAL), or :CONSTRAINTS (some choice
satisfies every literal and the constraints cannot hold)."
      (documentation 'reason-literal 'function)
      "The body literal, as the rule has it, that no choice of facts gets past; NIL for :CONSTRAINTS."
      (documentation 'reason-index 'function)
      "The 0-based position of REASON-LITERAL in RULE-BODY; NIL for :CONSTRAINTS."
      (documentation 'reason-core 'function)
      "For :CONSTRAINTS, the irreducible core of the first choice of facts: a list of (constraint . origin),
origin (:rule i) or (:premise j fact); NIL for the other kinds.")
