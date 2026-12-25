(in-package #:constraint-logic-protocol)

;;; Programs: rules and base facts, evaluated by a backend on every write.

(defvar *constraint-logic-backend* nil
  "The default backend, NIL until a backend system is loaded or the caller binds it.")

(defvar *constraint-logic-budget* 10000
  "The step budget of a write given none: a finite integer. The number is the implementation's.")

(defclass program () ()
  (:documentation "A constraint-logic program. MAKE-PROGRAM makes them."))

(define-stub default-backend ()
  "*CONSTRAINT-LOGIC-BACKEND*.")

(define-stub make-program (&key rules facts backend store budget (termination :budget))
  "A program of RULES and FACTS, checked and evaluated from nothing through the backend.")

(define-stub program-rules (program)
  "The rules of PROGRAM, as RULE objects, in order.")

(define-stub program-base-facts (program)
  "The base facts of PROGRAM, in canonical form.")

(define-stub program-backend (program)
  "The backend of PROGRAM.")

(define-stub program-store (program)
  "The store of PROGRAM.")

(define-stub program-facts (program &key relation)
  "The constrained facts of PROGRAM's model (of RELATION when given), sorted by CONSTRAINED-FACT<.")

(define-stub program-complete-p (program)
  "NIL when the last evaluation stopped at a budget.")

(define-stub program-steps (program)
  "The steps the last evaluation took.")

(define-stub program-termination (program)
  ":STATIC or :BUDGET, and the budgeted relations: CHECK-TERMINATION of the program.")

(define-stub assert-fact (program fact &key where budget)
  "Add the base fact FACT, an atom, under the constraints WHERE, and evaluate. Returns PROGRAM.")

(define-stub retract-fact (program fact &key where budget)
  "Remove the base fact FACT under the constraints WHERE, and evaluate. Returns PROGRAM.")

(define-stub query (program pattern &key where)
  "The answers to the atom PATTERN under the constraints WHERE: canonical constrained facts over PATTERN's
variables, sorted. Second value: complete-p.")

(define-stub holds-p (program ground-atom)
  "True when a fact of PROGRAM's model covers GROUND-ATOM.")

(define-stub explain (program fact)
  "The proof of the first fact of the model that covers FACT (a ground atom or a constrained fact); else the
WHY-NOT of a ground atom, or NIL for a constrained fact.")

(define-stub why-not (program ground-atom)
  "NIL when GROUND-ATOM holds, else its WHY-NOT.")
