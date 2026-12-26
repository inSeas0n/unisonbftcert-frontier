/-
  Negative Control 09 (Axiom Ceiling): A theorem invoking `Classical.em` pulls `Classical.choice`
  and MUST fail the strict `<= {propext}` `#guard_msgs` axiom pin with rc = 1 (zero literal holes).
-/
import UnisonBftCert

private theorem neg_09_uses_classical (P : Prop) : P ∨ ¬ P :=
  Classical.em P

/-- info: 'neg_09_uses_classical' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms neg_09_uses_classical
