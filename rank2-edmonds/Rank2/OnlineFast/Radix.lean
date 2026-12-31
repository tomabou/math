import Rank2.OnlineFast.Multi

/-! A single constant suffices for all the polynomial primitives. -/
set_option autoImplicit false
namespace Rank2.OnlineFast
open Fast
variable {k : ℕ} {ε δ : ℝ}

structure Radix (k : ℕ) (ε : ℝ) : Prop where
  min : 2 ≤ k
  pos : 0 < ε
  fast : ((2*k:ℕ):ℝ) < (k:ℝ)^(1+ε/4)

theorem radix_for (hε : 0 < ε) : ∃ k : ℕ, Radix k ε := by
  obtain ⟨k,hk,h⟩ := radix (by linarith : 0 < ε/4)
  exact ⟨k,hk,hε,h⟩

theorem Radix.loose (h : Radix k ε) (hd : ε/4 ≤ δ) :
    ((2*k:ℕ):ℝ) < (k:ℝ)^(1+δ) := by
  have hk : 1 ≤ k := Nat.le_trans (by decide) h.min
  exact h.fast.trans_le (Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast hk) (add_le_add_right hd _))

theorem Radix.mono (h : Radix k ε) (hd : ε ≤ δ) : Radix k δ :=
  ⟨h.min,h.pos.trans_le hd,h.loose (by linarith)⟩

theorem Radix.conv (h : Radix k ε) : ∃ D P, 0 < D ∧ Family k ε D P :=
  family h.min h.pos (h.loose (by linarith [h.pos]))

theorem Radix.eval (h : Radix k ε) : ∃ D P, 0 < D ∧ Multi k ε D P :=
  multipoint h.min h.pos (h.loose (by linarith [h.pos]))

end Rank2.OnlineFast
