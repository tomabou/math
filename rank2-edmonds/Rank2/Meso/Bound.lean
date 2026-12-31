import Rank2.Meso.Chain

/-! A single polynomial charges the peak and the additive increase in the output height. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Meso
open Matrix Run Code Pencil Polynomial

variable {d n p m i j k u v l w A B Q G t h b c : ℕ} {ε δ D e α β γ : ℝ}
  {P H : ℕ[X]} {q r : Stage d n p m} {t₁ t₂ : ℝ}

def capacity (A : ℕ) : ℕ[X] := C A * (1 + X)^2 * (C 2*X+C 7)

def peak (A : ℕ) (P : ℕ[X]) := P.comp (X + capacity A) + capacity A

theorem max_loss (hc : c ≤ A*(width m)^2) (hb : b ≤ t) (hm : m ≤ t) :
    loss c b ≤ (capacity A).eval t := by
  simp only [loss,capacity,eval_mul,eval_add,eval_C,eval_pow,eval_X,eval_one]
  have hi := hc.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_left hm 1) 2))
  exact Nat.mul_le_mul hi (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hb) 7)

theorem Performs.done (hq : Performs q i j c w P) (hc : c ≤ A*(width m)^2) :
    Stage.Achieves q i j w (peak A P) := by
  intro K _ _ g b h z a s x hz ha hx hi
  obtain ⟨y,hy,hb,hj⟩ := hq K g b h z a s x hz ha hx hi
  have hh := max_loss (A := A) hc (t := b+d+m+h) (b := b) (by omega) (by omega)
  have ht := max_loss (A := A) hc (t := b+d+m) (b := b) (by omega) (by omega)
  refine ⟨_,hy.weaken le_rfl ?_,hb.mono (Nat.add_le_add_left ?_ _),hj⟩
  · simp only [peak,eval_add,eval_comp,eval_X]
    exact (eval_mono P (Nat.add_le_add_left hh _)).trans (Nat.le_add_right ..)
  · rw [peak,eval_add]
    exact ht.trans (Nat.le_add_left ..)

end Rank2.Meso
