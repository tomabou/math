import FastLDMI.Blocking.Flush
import FastLDMI.MM.Exponent

/-!
The exact integral tensor with shape (1,1,1/2) suffices for each flush.
No real exponent or real comparison is used during execution.
-/

namespace FastLDMI.Blocking.Root
open MM
noncomputable section

variable {K : Type} [Field K] {m n k W : ℕ} {g : Seed} {C ε : ℝ}

abbrev Rate (g : Seed) (ε C : ℝ) := Certified g 1 1 (1/2) (2+ε) C

theorem cap_pos : 1 ≤ cap m n k := by unfold cap; omega

theorem cap_inner : k ≤ ⌈(cap m n k : ℝ) ^ (1/2:ℝ)⌉₊ := by
  rw [← Real.sqrt_eq_rpow]
  have h : (k : ℝ)^2 ≤ cap m n k := by
    exact_mod_cast (show k^2 ≤ cap m n k from Nat.le_add_left _ _)
  exact Nat.cast_le (α := ℝ) |>.mp ((Real.le_sqrt_of_sq_le h).trans (Nat.le_ceil _))

theorem rate_ok (h : Rate g ε C) (a : Mat K m k) (b : Mat K k n) :
    (g.run (cap m n k) a b).value = product a b ∧
      (g.work K (cap m n k) m n k : ℝ) ≤ C * (cap m n k : ℝ)^(2+ε) := by
  have y : ∀ t : ℕ, t ≤ ⌈(t:ℝ)^(1:ℝ)⌉₊ := by simp
  have a1 : m ≤ cap m n k := by unfold cap; omega
  have a2 : n ≤ cap m n k := by unfold cap; omega
  have q := h.valid cap_pos (a1.trans (y _)) (a2.trans (y _)) cap_inner a b
  exact ⟨q.1,by simpa only [Seed.run_eq] using q.2⟩

theorem thin_ok (h : Rate g ε C) : Thin g :=
  fun a b => (rate_ok h a b).1

def price (C ε : ℝ) (W : ℕ) := (C+250) * (W:ℝ)^(1+ε)

theorem price_pos (hc : 0 < C) (he : 0 < ε) (hw : 1 ≤ W) : 250 ≤ price C ε W := by
  unfold price
  have h := Real.one_le_rpow (show 1 ≤ (W:ℝ) from by exact_mod_cast hw)
    (show 0 ≤ 1+ε by linarith)
  exact (show 250 ≤ C+250 by linarith).trans (le_mul_of_one_le_right (by positivity) h)

theorem fee_le (h : Rate g ε C) (he : 0 < ε) (hw : cap m n k ≤ W) :
    (Buffer.fee g K m n k : ℝ) ≤ price C ε W * cap m n k := by
  have hc := h.pos
  have low : 1 ≤ (cap m n k : ℝ) := by exact_mod_cast (cap_pos (m := m) (n := n) (k := k))
  have lim : ((m+n+1:ℕ):ℝ)^2 ≤ (cap m n k : ℝ)^(2+ε) := by
    have xy : ((m+n+1:ℕ):ℝ) ≤ cap m n k := Nat.cast_le.mpr (Nat.le_add_right _ _)
    calc
      _ ≤ (cap m n k : ℝ)^2 := pow_le_pow_left₀ (by positivity) xy _
      _ ≤ _ := by
        simpa using Real.rpow_le_rpow_of_exponent_le low
          (show (2:ℝ) ≤ 2+ε by linarith)
  have c := (rate_ok h (fun _ : Fin m => fun _ : Fin k => (0:K))
    (fun _ : Fin k => fun _ : Fin n => (0:K))).2
  unfold Buffer.fee price
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
  calc
    _ ≤ (C+250) * (cap m n k : ℝ)^(2+ε) := by
      rw [add_mul]
      exact add_le_add c (mul_le_mul_of_nonneg_left lim (by norm_num))
    _ = (C+250) * (cap m n k : ℝ)^(1+ε) * cap m n k := by
      rw [mul_assoc,← Real.rpow_add_one (by linarith : (cap m n k:ℝ) ≠ 0)]
      ring_nf
    _ ≤ _ := by
      have hpow := Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le (α := ℝ) |>.mpr hw)
        (show 0 ≤ 1+ε by linarith)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow (by positivity)) (by positivity)

end
end FastLDMI.Blocking.Root
