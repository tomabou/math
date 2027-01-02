import NR15.Flag.GateExtremes

/-! When the side is empty, the heavy response has just two terms.
In particular an active correction with invisible stem and no
earlier contact can cover a surviving copy at most once. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Pf.Tag.Setting
open NR53 NR53.Wedge NR53.Skew Module NR15.Tier.Tree Finset
open scoped Classical
variable {F N C H J : Type} [Field F] [DecidableEq N] [Fintype N] [Fintype C] [Fintype H]
  {o : C → H} {stem : H → N} {v : C → N → F}
  {start : Dual F (N → F)} {hub : N} {arm : J → N → F}
  {A : Wedge.Form F (N → F)} {U W : Submodule F (N → F)}
  {i j k : J} {x y z : N → F} {b : F} {p : H} {order : J → ℕ}

variable {B : Set J}
local notation "D" => direct o stem v start hub arm
variable (g : (direct o stem v start hub arm).NeutralFree A)
    (h : covers A start hub o stem v arm B U)

omit [Fintype H] [Fintype C] [Fintype N] in
theorem scalar_zero (e : Dual F (N → F)) (a : F) :
    response e (algebraMap F _ a) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one,map_smul]
  simp [response]

omit [Fintype H] [Fintype C] [Fintype N] in
theorem bare (A : Wedge.Form F (N → F)) (start : Dual F (N → F))
    (hub : N) (x : N → F) :
    Heavy.update A start hub 1 x =
      start (axis F hub) • x - start x • axis F hub := by
  change response start (A.C (gen F (axis F hub) * gen F x * 1)) = _
  rw [mul_one,A.two,map_add,scalar_zero,add_zero,response_pair]

theorem first_choice (h : covers A start hub o stem v arm B U) (a : i ∈ B) :
    start (axis F hub) • arm i - start (arm i) • axis F hub ∈ U := by
  have k := h _ a (choices o)
  rw [← bare A]
  simpa [used,product,choices] using k

end NR15.Flag.Pf.Tag.Setting

