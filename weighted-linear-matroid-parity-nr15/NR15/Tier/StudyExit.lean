import NR15.Tier.StudyCore
import NR15.Tier.StudyDelivered
/-! Correctness of the numerical compiler from the issued table
to the signed all-test result. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Study.Record
open NR53 NR53.Front NR53.Phys NR53.Phase NR15.Digit Finset
open NR15.Flag.Ordered NR15.Tier.Study.Witness.Endpoint NR15.Run
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {σ : ℝ} {s : Passes F σ}
  (u : Record s) (j : SignedTerminal.Job F)

abbrev Sheet (F : Type) := Crown.Output F × ℕ

def Issued (t : Stage F) (x : Digit.Frame F) (a : Mem F) (o : Sheet F) :=
  ∃ (b : Witness t x) (e : b.Endpoint a) (d : Family e) (ι : Crown.Cells d → ℕ),
    Crown.Valid d e.d.R (arrival t x a) e.Q ∧ e.Registered ∧
    Crown.Stored d e.d.R (arrival t x a) ι o.1 ∧ ∀ i, ι i < o.2

variable {γ : OA.Service F} {o : Sheet F} {Z₀ : ℝ}

theorem obtained (m : Issued (node s j) (u.rotated j) (u.query j) o)
    (w : 1 ≤ Z₀) (g : OA.Engine γ (span (node s j)) Z₀) :
    ∃ y, Core γ (j.t.x.pairs,o) y (Witness.Endpoint.budget (node s j) Z₀) ∧ (j.test s).Correct y := by
  obtain ⟨b,e,d,ι,v,r,st,k⟩ := m
  obtain ⟨z⟩ := e.chosen
  obtain ⟨Y,c,key,pr,h,q⟩ := core v r st z w k g
  have a := u.terminal j z pr h
  exact ⟨Y,c,Decode.Lists.correct q a⟩

def overhead (C k n : ℕ) := (C:ℝ) * (logFactor n:ℝ)^k

theorem overhead_one {C : ℕ} (c : 1 ≤ C) (k n : ℕ) :
    1 ≤ overhead C k n :=
  one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr c)
    (one_le_pow₀ (Nat.one_le_cast.mpr (logFactor_pos _)))

theorem adjusted (t : Stage F) (C k : ℕ) (p : 1 ≤ σ) :
    Witness.Endpoint.budget t (overhead C k (span t)) ≤
      (12*C:ℝ) * Digit.rate σ k (rank t) (span t) := by
  have g := sup t
  have m : ((rank t:ℝ)+1) ≤ 2 * (rank t:ℝ)^σ := by
    have z : (1:ℝ) ≤ rank t := Nat.one_le_cast.mpr g.1
    linarith [Real.self_le_rpow_of_one_le z p]
  have n : ((span t:ℝ)+1) ≤ 2 * (span t:ℝ) := by
    linarith [Nat.one_le_cast (α:=ℝ) |>.mpr g.2.2.1]
  have q : overhead C k (span t) ≤ (C:ℝ)*(logFactor (span t + rank t):ℝ)^k :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (Nat.cast_le.mpr (logFactor_mono (Nat.le_add_right _ _))) _) (by positivity)
  rw [Witness.Endpoint.budget]
  exact (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left n (by positivity))
    m (by positivity) (by positivity)) q (by unfold overhead; positivity) (by positivity)).trans_eq
    (by unfold Digit.rate; ring)

theorem ceiling (t : Stage F) (C k : ℕ) (p : 1 ≤ σ) :
    Witness.Endpoint.budget t (overhead C k (span t)) ≤
      ((12*C*Digit.scale σ 360 k:ℕ):ℝ) * t.bill σ k := by
  have g := sup t
  have a := Digit.rate_le k (zero_le_one.trans p) g.2.2.2.1 g.2.2.2.2
  refine (adjusted t C k p).trans ((mul_le_mul_of_nonneg_left a (by positivity)).trans_eq ?_)
  push_cast
  simp only [Stage.bill,mul_assoc]

end NR15.Tier.Study.Record
