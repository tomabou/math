import FastLDMI.Audit.Field.Dispatch

/-! Carry the test of the fixed control trees to the actual splice
programs, including their literal-oracle implementations. -/
namespace FastLDMI.Audit.FieldCheck
open LDMI Reduction Reduction.Physical

set_option synthInstance.maxSize 1800
variable {K W I J A B : Type} {o : Ops K W}

theorem attached_at {f : A → I ⊕ J} {g : A × I → B} {h : A × J → B}
    {p : Code o f} {l : Code o g} {r : Code o h}
    (e : attached (Code.casesSum p l r).control = true) :
    copy p.control = true ∧ attached p.control = true ∧ attached l.control = true ∧
    attached r.control = true := by
  simpa only [Code.control,attached,Bool.and_eq_true,and_assoc] using e

theorem matched [Field K] [DecidableEq K] {z : K → Bool}
    (h : ZeroOracle z) (n x y : ℕ) :
    let w := shape K n x y
    attached (fromTest h (front K n x y)).control = true ∧
    attached (fromTest h w.prepare.code).control = true ∧
    attached (fromTest h w.finish.code).control = true ∧
    attached (fromTest h (back K n x y)).control = true := by
  have g := (congrArg wiredAt (fixed h n x y)).trans tag_ok
  simpa only [wiredAt,Bool.and_eq_true,and_assoc] using g

end FastLDMI.Audit.FieldCheck
