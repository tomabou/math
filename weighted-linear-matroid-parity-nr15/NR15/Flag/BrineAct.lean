import NR15.Flag.Brine
/-! Evaluating the adjusted arm contact using only stored
mixed entries. A white pivot costs no missing white-white
lookup, as its coefficient on a black arm vanishes. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Brine
open NR53 NR15.Run NR15.Flag.Numerical Finset Module
open NR15.Flag.Ordered NR15.Flag.Ordered.Pale NR15.Flag.Ordered.Bundle
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {N : ℕ}
    {i j k l n m o p t r h : ℕ} {δ : ℝ}
    {ι : Type} {T : ι → ℝ}

variable {B : Wedge.Form F (Fin N → F)} {P Q : Mix.Reg F N}
    {G : Grid F} {U V Z : Fin N → F}
    {a : Data F} {M : Mem ℕ} {b : Ids} {pivot : ℕ}

theorem observe
    (l : i < Bundle.count a.1.1) (g : Bundle.black a.1.1 i = true)
    (u : Set.InjOn (name a.1.1) (range (Bundle.count a.1.1))) (t : j ∈ Tile.names b)
    (f : Mix.Covers B.val P Q G)
    (seen : P false (M j) V)
    (arm : Q true (name a.1.1 i) U)
    (pay : debitAt a i ≠ 0 → Q true pivot Z) :
    table ((b,M,pivot),a,G) j (name a.1.1 i) =
      B.val (U - debitAt a i • Z) V := by
  rw [get l g u t,f true _ _ seen _ _ arm]
  rw [map_sub,LinearMap.sub_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,
    B.skew U V,B.skew Z V]
  by_cases h : debitAt a i = 0
  · rw [h]
    ring
  rw [f true _ _ seen _ _ (pay h)]
  ring

end NR15.Flag.Aux.Brine
