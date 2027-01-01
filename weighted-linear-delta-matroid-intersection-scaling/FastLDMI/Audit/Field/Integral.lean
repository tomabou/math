import FastLDMI.Audit.Field.Fixed

/-!
For the four actual reduction trees the rational view of the weights
cannot introduce a non-integral slot. There is no halving instruction,
even in an unselected branch. Field division is also absent at these
four stages. The elimination phase has its own reciprocal rule.
-/
namespace FastLDMI.Audit.FieldCheck
open LDMI Reduction Reduction.Physical

set_option synthInstance.maxSize 1800
set_option maxRecDepth 8192

def simple : Control → Bool
  | .half | .reciprocal => false
  | .seq a b | .pair a b | .scan _ _ a b => simple a && simple b
  | .cond p a b | .casesOpt p a b | .casesSum p a b => simple p && simple a && simple b
  | .tab _ _ a => simple a
  | _ => true

def four (w : Control × Control × Control × Control) :=
  simple w.1 && simple w.2.1 && simple w.2.2.1 && simple w.2.2.2

set_option maxHeartbeats 10000000 in
private theorem four_eq : four (frames ℚ 0 0 0) = true := by
  decide +kernel

theorem integral {K : Type} [Field K] [DecidableEq K] {z : K → Bool}
    (h : ZeroOracle z) (n x y : ℕ) :
    let w := shape K n x y
    simple (fromTest h (front K n x y)).control = true ∧
    simple (fromTest h w.prepare.code).control = true ∧
    simple (fromTest h w.finish.code).control = true ∧
    simple (fromTest h (back K n x y)).control = true := by
  have g := (congrArg four (fixed h n x y)).trans four_eq
  simpa only [four,Bool.and_eq_true,and_assoc] using g

end FastLDMI.Audit.FieldCheck
