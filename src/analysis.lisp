(in-package #:constraint-logic-protocol)

;;; Open positions and the static termination check.

(define-stub open-positions (rules facts)
  "The open argument positions of the relations of RULES (rule forms or rules) and FACTS (fact forms or
constrained facts): ((relation index...) ...), relations by LOGIC-PROTOCOL:TERM<, indexes ascending.")

(define-stub check-termination (rules &key facts)
  ":STATIC when no relation of a recursive component has an open position; else :BUDGET and, as the second
value, the budgeted relations by TERM<.")
