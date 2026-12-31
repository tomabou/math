import Rank2.Padding
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

/-! From one integral formula to a uniform family of costed programs
on arbitrary rectangular shapes. -/
set_option autoImplicit false
noncomputable section

namespace Rank2.MM

def side (n : ℕ) (a : ℝ) : ℕ := ⌈(n : ℝ)^a⌉₊

def Speed (a b c s : ℝ) : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ (n : ℕ), 0 < n →
    ∀ (I J S : Type) [Fintype I] [Fintype J] [Fintype S],
      Fintype.card I ≤ side n a → Fintype.card J ≤ side n b → Fintype.card S ≤ side n c →
      ∃ (p : Product I J S) (w : ℕ), Valid p w (C*n) ∧ (w : ℝ) ≤ C*(n : ℝ)^s

theorem absorb (A : ℕ) {r y : ℝ} (hr : 0 ≤ r) (hy : r < y) :
    ∃ D : ℝ, 0 < D ∧ ∀ t : ℕ, (A : ℝ) * (t+1 : ℝ) * r^t ≤ D * y^t := by
  have ht : 0 < y-r := sub_pos.mpr hy
  have hy' : 0 < y := hr.trans_lt hy
  let D : ℝ := (A:ℝ) + 1 + A*r/(y-r)
  have hd : 0 < D := by unfold D; positivity
  have hstep : D*r + A*r ≤ D*y := by
    have h : (A:ℝ)*r ≤ D*(y-r) :=
      (div_le_iff₀ ht).mp (by unfold D; exact le_add_of_nonneg_left (by positivity))
    linarith
  refine ⟨D,hd,?_⟩
  intro t
  induction t with
  | zero =>
    simp only [Nat.cast_zero, zero_add, mul_one, pow_zero]
    unfold D
    exact le_trans (le_add_of_nonneg_right (by norm_num))
      (le_add_of_nonneg_right (by positivity))
  | succ t ih =>
    rw [Nat.cast_succ, pow_succ, pow_succ]
    have hpow := pow_le_pow_left₀ hr hy.le t
    calc
      _ = ((A:ℝ)*(t+1)*r^t)*r + (A:ℝ)*r*r^t := by ring
      _ ≤ (D*y^t)*r + (A:ℝ)*r*y^t := by gcongr
      _ = (D*r + A*r)*y^t := by ring
      _ ≤ D*y*y^t := mul_le_mul_of_nonneg_right hstep (by positivity)
      _ = _ := by ring

theorem side_pad {n d t i : ℕ} {a : ℝ} (ha : 0 ≤ a) (hn : n ≤ d^t)
    (hi : side d a ≤ i) : side n a ≤ i^t := by
  unfold side at *
  apply Nat.ceil_le.mpr
  have hnd : (n:ℝ) ≤ (d:ℝ)^t := by exact_mod_cast hn
  apply (Real.rpow_le_rpow (by positivity) hnd ha).trans
  rw [Nat.cast_pow, ← Real.rpow_natCast_mul (by positivity), mul_comm,
      Real.rpow_mul_natCast (by positivity)]
  exact pow_le_pow_left₀ (by positivity) (Nat.ceil_le.mp hi) _

namespace Formula
variable {a b c s : ℝ} {d i j k r : ℕ}

theorem speed (F : Formula i j k r) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 2 ≤ d) (hi : side d a ≤ i) (hj : side d b ≤ j) (hk : side d c ≤ k)
    (harea : Areas i j k r) (hr : (r:ℝ) < (d:ℝ)^s) : Speed a b c s := by
  have hd1 : 1 < (d:ℝ) := by exact_mod_cast hd
  have hs : 0 ≤ s := by
    apply (Real.rpow_le_rpow_left_iff hd1).mp
    rw [Real.rpow_zero]
    exact (show 1 ≤ (r:ℝ) by exact_mod_cast harea.rPos).trans hr.le
  obtain ⟨L,hL⟩ := F.exists_bound
  obtain ⟨D,hD,hcost⟩ := absorb (constant i j k r L + 24) (Nat.cast_nonneg _) hr
  let C := 1 + extra i j k r L + ⌈D*(d:ℝ)^s⌉₊
  have he : extra i j k r L ≤ C := by unfold C; omega
  have hDc : D*(d:ℝ)^s ≤ C := (Nat.le_ceil _).trans
    (Nat.cast_le.mpr (Nat.le_add_left ..))
  refine ⟨C,by unfold C; omega,?_⟩
  intro n hn I J S _ _ _ hx hy hz
  let t := Nat.log d n + 1
  have hlo : n ≤ d^t := (Nat.lt_pow_succ_log_self (by omega : 1 < d) _).le
  have hhi : d^t ≤ d*n := by
    rw [show t = Nat.log d n + 1 from rfl,pow_succ']
    exact Nat.mul_le_mul_left d (Nat.pow_log_le_self d hn.ne')
  have ht : t ≤ n := Nat.log_lt_of_lt_pow hn.ne'
    (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hd _))
  obtain ⟨p,hp⟩ := padded_power hL harea t (hx.trans (side_pad ha hlo hi))
    (hy.trans (side_pad hb hlo hj)) (hz.trans (side_pad hc hlo hk))
  refine ⟨p,_,hp.weaken le_rfl (by rw [Nat.mul_comm t]; exact Nat.mul_le_mul he ht),?_⟩
  calc
    _ ≤ D*((d:ℝ)^s)^t := by simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      Nat.cast_pow] using hcost t
    _ = D*((d:ℝ)^t)^s := by
      rw [← Real.rpow_mul_natCast (by positivity), ← Real.rpow_natCast_mul (by positivity),
        mul_comm s]
    _ ≤ D*((d:ℝ)*n)^s := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hhi) hs) hD.le
    _ = D*(d:ℝ)^s*(n:ℝ)^s := by rw [Real.mul_rpow (by positivity) (by positivity),mul_assoc]
    _ ≤ (C:ℝ)*(n:ℝ)^s := mul_le_mul_of_nonneg_right hDc (by positivity)
end Formula

end Rank2.MM
