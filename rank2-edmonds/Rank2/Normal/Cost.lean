import Rank2.Normal.Run
import Rank2.Internal.AuditTheorem

/-! Uniform overhead for the simple sublanguage. The new solver has
the identical specification, including the polynomial for rational peaks. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Normal
open Run Audit

variable {A B C : Wire} {n p m l d b w : ℕ} {K : Type} [Field K] [DecidableEq K] {h : K → ℕ}

open Polynomial Pencil Assembly
variable {t : Program n p m} {P : ℕ[X]} {full : Bool} {ε D : ℝ}

theorem budget_mono {u : ℕ} (hu : u ≤ w) : budget u m ≤ budget w m :=
  Nat.add_le_add_right (Nat.mul_le_mul_left 16 hu) _

theorem works (ht : Audit.Solves full t w P) :
    Assembly.Works full (restore t) (budget w m) P := by
  constructor
  · intro K _ _ a
    obtain ⟨hr,hw,ho⟩ := ht.1 K a
    obtain ⟨he,hv,_⟩ := restore_ok t (fun _ => 0) a
    dsimp only
    rw [he]
    exact ⟨hr,hv.trans (budget_mono hw),ho⟩
  · intro a
    obtain ⟨hr,hw,hp,ho⟩ := ht.2 a
    obtain ⟨he,hv,hb⟩ := restore_ok t bits a
    unfold Returns
    rw [he]
    exact ⟨hr,hv.trans (budget_mono hw),hb.trans hp,ho⟩

theorem rate (hε : 0 < ε)
    (h : (w:ℝ) ≤ D*((extent n p m:ℝ)^(9/4+ε)+(width m:ℝ)^(exponent full ε))) :
    (budget w m:ℝ) ≤ (16*D+3)*
      ((extent n p m:ℝ)^(9/4+ε)+(width m:ℝ)^(exponent full ε)) := by
  have he : (1:ℝ) ≤ exponent full ε := by
    cases full <;> simp [exponent] <;> linarith
  have h₁ : (width m:ℝ) ≤ (width m:ℝ)^(exponent full ε) := by
    simpa using Real.rpow_le_rpow_of_exponent_le (width_one m) he
  have h₂ : ((1+3*m : ℕ):ℝ) ≤ 3*(width m:ℝ) := by
    unfold width
    push_cast
    linarith
  have h₃ : (0:ℝ) ≤ (extent n p m:ℝ)^(9/4+ε) := by positivity
  unfold budget
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [h,h₁,h₂,h₃]

end Rank2.Normal
