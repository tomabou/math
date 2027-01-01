import FastLDMI.Audit.Field.Bounds

/-! No additional size header is needed by either splice. -/
namespace FastLDMI.Audit.FieldCheck
open LDMI Reduction Reduction.Physical

set_option synthInstance.maxSize 1800
set_option maxHeartbeats 400000

theorem affine (K : Type) [Field K] [DecidableEq K] (n x y : ℕ) :
    let w := shape K n x y
    let d : Dimensions := ⟨n,x,y⟩
    bounded d (front K n x y) ∧ bounded d w.prepare.code ∧
    bounded d w.finish.code ∧ bounded d (back K n x y) := by
  let w := shape K n x y
  let v := grid K ℚ n (x+1) (y+1)
  let d : Dimensions := ⟨n,x,y⟩
  have a := of_short (D := d) false (Skew.CodeGen.grow K ℚ n x y).short
  have b := of_short (D := d) true (Compile.transform v).short
  have c := of_short (D := d) true w.prepare.short
  have e := of_short (D := d) true w.finish.short
  have f := of_short (D := d) true (Compile.answer v).short
  have g := of_short (D := d) false (Skew.CodeGen.shrink K ℚ n x y).short
  exact ⟨⟨a,True.intro,b⟩,c,e,f,g⟩

end FastLDMI.Audit.FieldCheck
