import NR15.Flag.PassPatchCost

/-! The standard replay fee already dominates the actual cost
of preparing its rows. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Bottom.Pass
open NR53 NR53.Phys NR53.Phys.Bands NR15.Run Finset Numerical Pale
open NR15.Tier
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {I : Type*} {T : I → ℝ} {N n i j k l s t v w a b : ℕ}
namespace Patch


def Fits (q : Request F) (R K : ℕ) :=
  Script.Compact (collect q.1.1) R ∧ Set.InjOn q.2.1.2 (range q.2.1.1) ∧
    steps q.1.1 ≤ K ∧ cost q.1.1 ≤ R

def fee (δ : ℝ) (R K k l : ℕ) := Script.bill δ R K l k

def service (δ : ℝ) (q : Request F) (Y : Grid F) (t : ℝ) :=
  Y = invoke q ∧ ∃ R K, Fits q R K ∧ fee δ R K q.2.1.1 (steps q.1.1) ≤ t

variable {δ : ℝ} (p : 0 < δ)

include p
theorem factor_le (R K : ℕ) : (R:ℝ) + 1 ≤ 60 * Script.fee δ R K := by
  have h : (1:ℝ) ≤ ((logFactor R:ℝ)+1)*((logFactor R:ℝ)+1) :=
    one_le_mul_of_one_le_of_one_le (by simp) (by simp)
  have v : (R:ℝ)+1 ≤ Script.fee δ R K :=
    (le_mul_of_one_le_left (by positivity) h).trans
      (le_mul_of_one_le_right (by positivity) (Loom.factor_one p K))
  linarith

theorem covers {q : Request F} {R K : ℕ} (h : Fits q R K) :
    (labor q:ℝ) ≤ fee δ R K q.2.1.1 (steps q.1.1) := by
  have e : labor q ≤ (R+1)*(q.2.1.1+steps q.1.1+1) := by
    rw [labor,Nat.mul_add (R+1) _ 1,Nat.mul_add (R+1) q.2.1.1 (steps q.1.1),Nat.mul_one,Nat.mul_comm _ q.2.1.1]
    have w : q.2.1.1*(cost q.1.1+1) ≤ q.2.1.1*(R+1) := Nat.mul_le_mul_left q.2.1.1 (Nat.succ_le_succ h.2.2.2)
    have y := Nat.le_mul_of_pos_left (steps q.1.1) (by omega : 0 < R+1)
    omega
  apply (Nat.cast_le.mpr e).trans
  unfold fee Script.bill
  push_cast
  exact mul_le_mul_of_nonneg_right (factor_le p _ _) (by positivity)

theorem paid : Bill F (service (F:=F) δ) := by
  apply Bill.uniform
  intro I a b T h
  choose R K f e using fun i => (h i).2
  have t : Budget T := fun i =>
    (Script.billed p).trans' (le_add_of_nonneg_left (by positivity)) |>.trans (e i)
  have u := paid_job t (fun i => (covers p (f i)).trans (e i))
  have v := Script.pays (b:=job ∘ a) (K:=K) p
    (fun i => (f i).1) (fun i => (f i).2.1) (fun i => (f i).2.2.1)
  exact (u.seq (v.mono e)).congr (fun i => (h i).1.symm)

end Patch
end NR15.Flag.Ordered.Bottom.Pass
