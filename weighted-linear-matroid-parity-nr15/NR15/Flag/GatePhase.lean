import NR15.Flag.GateBare
import NR15.Flag.OrderedTrace

/-! Local trichotomy for a surviving heavy direction. It is a
start contact, equivalent to the visible hub, or has the three
vanishing conditions of the middle regime. -/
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

open NR15.Flag.Ordered
include g h

theorem start_quiet (a : i ∈ B) (e : start (arm i) = 0) (p : arm i ∉ U) :
    start (axis F hub) = 0 ∧ ∀ j ∈ B, start (arm j) = 0 := by
  constructor
  · by_contra t
    have z := first_choice h a
    rw [e,zero_smul,sub_zero] at z
    exact p (by simpa only [inv_smul_smul₀ t] using U.smul_mem (start (axis F hub))⁻¹ z)
  obtain ⟨x,w,y⟩ := separate p
  intro j m
  apply (mul_eq_zero.mp _).resolve_left y
  rw [cross_start g h a m _ w,e,mul_zero]

theorem aligned_hub (a : i ∈ B) (p : arm i ∉ U) (q : axis F hub ∉ U) :
    Leads U (arm i) (axis F hub) := by
  obtain ⟨e,m,n⟩ := separate q
  have d : arm i - (e (arm i) / e (axis F hub)) • axis F hub ∈ U := by
    by_contra t
    obtain ⟨f,u,r⟩ := separate t
    apply r
    rw [map_sub,map_smul,smul_eq_mul,sub_eq_zero,div_mul_eq_mul_div,eq_div_iff n,
      cross_hub g h a f e u m]
  exact ⟨_,fun x => p (by simpa [x] using d),d⟩

end NR15.Flag.Pf.Tag.Setting

