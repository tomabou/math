import Rank2.UniformMM.Arrays
import Rank2.FastSpec

/-! A single fixed configuration, with simultaneous construction,
execution, arithmetic correctness and height bounds for every size. -/
set_option autoImplicit false
namespace Rank2.UniformMM

def Solves (B : Config) (C : ℕ) (a b c s : ℝ) : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (h w q : ℕ),
    h ≤ MM.side n a → w ≤ MM.side n b → q ≤ MM.side n c →
    let p := B.build n h w q
    ∃ u, MM.Valid p.code u (C*n) ∧ ((p.work+u : ℕ) : ℝ) ≤ C*(n : ℝ)^s

def Speed (a b c s : ℝ) : Prop :=
  ∃ (B : Config) (C : ℕ), 0 < C ∧ Solves B C a b c s

open MM.Formula
variable {a b c s : ℝ} {d i j k r : ℕ}

theorem fixed_formula (F : MM.Formula i j k r) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 2 ≤ d) (hi : MM.side d a ≤ i) (hj : MM.side d b ≤ j) (hk : MM.side d c ≤ k)
    (harea : Areas i j k r) (hr : (r:ℝ) < (d:ℝ)^s) :
    ∃ C, 0 < C ∧ Solves (config d F) C a b c s := by
  have hd1 : 1 < (d:ℝ) := by exact_mod_cast hd
  have hs : 0 ≤ s := by
    apply (Real.rpow_le_rpow_left_iff hd1).mp
    rw [Real.rpow_zero]
    exact (show 1 ≤ (r:ℝ) by exact_mod_cast harea.rPos).trans hr.le
  obtain ⟨L,hL⟩ := F.exists_bound
  obtain ⟨D,hD,hprice⟩ := MM.absorb (totalC d i j k r L + reserve) (Nat.cast_nonneg _) hr
  let C := 1 + (extra i j k r L + cutoff) + ⌈D*(d:ℝ)^s⌉₊
  have he : extra i j k r L + cutoff ≤ C := by unfold C; omega
  have hDc : D*(d:ℝ)^s ≤ C := (Nat.le_ceil _).trans
    (Nat.cast_le.mpr (Nat.le_add_left ..))
  refine ⟨C, by unfold C; omega, ?_⟩
  intro n hn h w q hx hy hz
  let t := (clock d n).val
  have ht : t = Nat.log d n + 1 := clock_val hd hn
  have hlo : n ≤ d^t := by rw [ht]; exact (Nat.lt_pow_succ_log_self (by omega : 1 < d) _).le
  have hhi : d^t ≤ d*n := by
    rw [ht,pow_succ']
    exact Nat.mul_le_mul_left d (Nat.pow_log_le_self d hn.ne')
  have htn : t ≤ n := by
    rw [ht]
    exact Nat.log_lt_of_lt_pow hn.ne'
      (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hd _))
  obtain ⟨u,hu,hp⟩ := compiled hL harea (hx.trans (MM.side_pad ha hlo hi))
    (hy.trans (MM.side_pad hb hlo hj)) (hz.trans (MM.side_pad hc hlo hk))
  have hheight : t*extra i j k r L + cutoff ≤ C*n := by
    have hh := Nat.add_le_add (Nat.mul_le_mul_right (extra i j k r L) htn)
      (Nat.le_mul_of_pos_left cutoff hn)
    rw [← Nat.left_distrib] at hh
    exact hh.trans ((Nat.mul_le_mul_left n he).trans_eq (Nat.mul_comm n C))
  refine ⟨u,hu.weaken le_rfl hheight,?_⟩
  calc
    _ ≤ (((totalC d i j k r L + reserve) * (t+1)*r^t : ℕ) : ℝ) := Nat.cast_le.mpr hp
    _ ≤ D*((d:ℝ)^s)^t := by simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      Nat.cast_pow] using hprice t
    _ = D*((d:ℝ)^t)^s := by
      rw [← Real.rpow_mul_natCast (by positivity), ← Real.rpow_natCast_mul (by positivity),
        mul_comm s]
    _ ≤ D*((d:ℝ)*n)^s := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hhi) hs) hD.le
    _ = D*(d:ℝ)^s*(n:ℝ)^s := by rw [Real.mul_rpow (by positivity) (by positivity),mul_assoc]
    _ ≤ (C:ℝ)*(n:ℝ)^s := mul_le_mul_of_nonneg_right hDc (by positivity)

theorem from_formula (F : MM.Formula i j k r) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 2 ≤ d) (hi : MM.side d a ≤ i) (hj : MM.side d b ≤ j) (hk : MM.side d c ≤ k)
    (harea : Areas i j k r) (hr : (r:ℝ) < (d:ℝ)^s) : Speed a b c s :=
  ⟨config d F, fixed_formula F ha hb hc hd hi hj hk harea hr⟩

variable {B : Config} {C n h w q : ℕ} {K : Type} [Field K] [DecidableEq K]

/-- Bound for the actual vector interpreter. Evaluation with an arbitrary
    observational instrument agrees on values and work. -/
theorem Solves.run (hp : Solves B C a b c s)
    (hn : 0 < n) (hx : h ≤ MM.side n a) (hy : w ≤ MM.side n b) (hz : q ≤ MM.side n c)
    {g : Gauge K} {x y : ℕ} {D E} {M : Array2 K h q} {N : Array2 K q w}
    (hM : Panel g D x (graph M)) (hN : Panel g E y (graph N)) :
    let z := B.run n (height g) M N
    graph z.val = graph M * graph N ∧
      (z.work : ℝ) ≤ C*(n:ℝ)^s ∧ z.peak ≤ x+y+C*n+2 ∧
      Panel g (D*E) (x+y+C*n) (graph z.val) ∧
      B.multiply n M N = z.val := by
  obtain ⟨u,hu,ht⟩ := hp n hn h w q hx hy hz
  obtain ⟨hm,hw,hh,hf⟩ := perform_valid hu hM hN
  exact ⟨hm,(Nat.cast_le.mpr hw).trans ht,hh,hf,(run_same B n M N (fun _ => 0) (height g)).1⟩

end Rank2.UniformMM
