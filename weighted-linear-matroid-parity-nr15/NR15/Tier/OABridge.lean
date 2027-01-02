import NR15.Tier.OATransfer
import NR15.Tier.StudySolve
/-! The empty-star case of the transfer fee has exactly the
black-by-total area used by the odd section calculation. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.OA.Transform
open NR53 NR53.Skew Matrix Finset NR15.Root.Schur
open NR15.Root.Flag NR15.Root.DNS NR15.Root.DNS.Spine
open NR15.Run
open NR15.Root.TF (Request)
open NR15.Root.Loom (Package)
open scoped Classical
variable {F I : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {h : I → I} {ρ e : I → ℕ} {χ : I → Bool} {f : I → F}
  {A : Sequence I F} {x : Input F} {n : ℕ}


open Study.Record (overhead)

def factor : ℕ := 2*2^30*3^6

theorem bound (n : ℕ) : 2*(Root.TF.scale n : ℝ) ≤ overhead factor 6 n := by
  have h : logFactor (n+1) ≤ 3*logFactor n := by
    by_cases a : n = 0
    · subst n; decide
    exact logFactor_scale (k:=2) (by omega)
  have w : (logFactor (n+1):ℝ)^6 ≤ (3*(logFactor n:ℝ))^6 := by
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast h) _
  unfold Root.TF.scale overhead factor
  push_cast
  linarith only [w]

theorem area (χ : I → Bool) :
    Root.TF.mass ∅ χ = (Fintype.card I+1)*(#(dark χ univ)+1)*2 := by
  simp only [Root.TF.mass,Root.Loom.darkQuota,Root.Loom.quota,show dark χ ∅ = ∅ by
    simp [dark],card_empty,tsub_zero]
  ring

theorem price (χ : I → Bool) (n : ℕ) :
    (Root.TF.fee ∅ χ n : ℝ) ≤ localBill χ (overhead factor 6 n) := by
  unfold Root.TF.fee localBill
  rw [area]
  push_cast
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (bound n) (by positivity)

theorem result {z : Package F} {w : I → I → F}
    (a : Root.TF.Reply K h f ρ ∅ e χ 0 x.2.2 A w z (Root.TF.scale n)) :
    Reply K h e χ f ρ x A (take z) (overhead factor 6 n) := by
  have d := a.valid
  refine ⟨a.accepted.flag,d.length,d.correct,d.supports.support,?_,?_⟩
  · have l : Fintype.card I + 1 ≤ Fintype.card I * 2 := by have := d.length;omega
    have m := (Nat.cast_le (α:=ℝ) |>.mpr (a.total.trans (Nat.mul_le_mul_right _ l)))
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,mul_assoc] at m
    exact m.trans (mul_le_mul_of_nonneg_left (bound n) (by positivity))
  intro _
  have v : (Root.TF.scale n:ℝ) ≤ overhead factor 6 n :=
    le_trans (by linarith [Nat.cast_nonneg (α:=ℝ) (Root.TF.scale n)]) (bound n)
  have m := (Nat.cast_le (α:=ℝ) |>.mpr a.restricted)
  rw [Nat.cast_mul] at m
  exact m.trans (mul_le_mul_of_nonneg_left v (by positivity))

theorem engine {j : Program F} (p : Root.TF.Sound F j) (n : ℕ) :
    Engine (service j) n (overhead factor 6 n) := by
  intro I _ _ K h e χ f ρ x m v
  obtain ⟨z,A,w,g,a⟩ := p (valid v) m
  exact ⟨A,take z,result a,runs j g (price χ n)⟩

end NR15.Tier.OA.Transform
