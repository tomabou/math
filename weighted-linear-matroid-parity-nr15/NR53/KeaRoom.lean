import NR53.GrebePowers

/-! The base amount is one logarithmic scan of the rectangle. The nonlinear term is charged only to the extra selected children. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery.Upper
open Matrix Finset Substitute Substitute.Pool
variable {F : Type} [Field F] {X Y : Pool F}
  {u n m N : ℕ} {s δ : ℝ}

def area (m N : ℕ) : ℝ := (m:ℝ)*N*logFactor (640*N)

def amount (s : ℝ) (m N u : ℕ) :=
  area m N + (N:ℝ)*excess s u

theorem cells (m N : ℕ) : (m:ℝ)*N ≤ area m N :=
  le_mul_of_one_le_right (by positivity) (by exact_mod_cast logFactor_pos _)

theorem enough (s : ℝ) (m N u : ℕ) : (m:ℝ)*N ≤ amount s m N u :=
  (cells m N).trans (le_add_of_nonneg_right (mul_nonneg (by positivity) (excess_nn ..)))

theorem high (p : 0 < m) (s : ℝ) (N u : ℕ) :
    (N:ℝ)*(1+excess s u) ≤ amount s m N u := by
  unfold amount
  rw [mul_add,mul_one]
  exact add_le_add_left ((le_mul_of_one_le_left (by positivity)
    (by exact_mod_cast p : (1:ℝ) ≤ m)).trans (cells m N)) _

/-! For a unary branch the doubled width is at most four. For a branching node it is at most six times the number of extra children. -/
theorem count_pow (t : 0 ≤ s) (a : n ≤ u+1) :
    ((n+n:ℕ):ℝ)^s ≤ (6:ℝ)^s * (1+excess s u) := by
  by_cases e : u ≤ 1
  · refine (Real.rpow_le_rpow (by positivity)
      (by exact_mod_cast (show n+n ≤ 6 by omega) : ((n+n:ℕ):ℝ) ≤ 6) t).trans ?_
    exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (excess_nn ..))
  have b : ((n+n:ℕ):ℝ) ≤ 6*((u-1:ℕ):ℝ) := by exact_mod_cast (show n+n ≤ 6*(u-1) by omega)
  refine (Real.rpow_le_rpow (by positivity) b t).trans ?_
  rw [Real.mul_rpow (by positivity) (by positivity)]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)

theorem scale (p : 0 < m) (t : 0 ≤ s) (b : n ≤ u+1)
    {d k : ℕ} (w : d ≤ k*N) :
    ((n+n:ℕ):ℝ)^s * d ≤ k*(6:ℝ)^s * amount s m N u := by
  have y : (d:ℝ) ≤ (k:ℝ)*N := by exact_mod_cast w
  have q := mul_le_mul (count_pow t b) y (by positivity)
    (mul_nonneg (by positivity) (add_nonneg zero_le_one (excess_nn ..)))
  refine q.trans ?_
  convert mul_le_mul_of_nonneg_left (high p s N u) (show 0 ≤ (k:ℝ)*(6:ℝ)^s by positivity)
    using 1
  ring

/-! The unpadded choice tariff bounds both matrix directions, including very thin tables. -/
structure Shape (m N : ℕ) (X Y : Pool F) : Prop where
  pos : 0 < m
  le : m ≤ N
  same : Y.n = X.n
  short : X.n+X.n ≤ 8*m
  rows : X.t ≤ 8*m
  cols : Y.t ≤ 8*N

def factor (s : ℝ) := 136 + 24 * (6:ℝ)^(s-1)

theorem factor_low (s : ℝ) : 136 ≤ factor s := by
  unfold factor
  exact le_add_of_nonneg_right (by positivity)

theorem plain (p : 1 ≤ s) (a : 0 < m) (b : n ≤ u+1) {d : ℕ} (w : d ≤ 8*N) :
    WideChoice.tariff s n d ≤ 8*(6:ℝ)^(s-1) * amount (s-1) m N u := by
  apply (WideChoice.use_plain ..).trans
  unfold wideTime
  have e := Real.rpow_le_rpow (show (0:ℝ) ≤ n by positivity)
    (show (n:ℝ) ≤ ((n+n:ℕ):ℝ) by simp) (show 0 ≤ s-1 by linarith)
  exact (mul_le_mul_of_nonneg_right e (Nat.cast_nonneg d)).trans
    (by simpa using scale a (show 0 ≤ s-1 by linarith) b w)

/-! Both products, the final square elimination, and the readout fit in the same local budget. -/
theorem Shape.core (h : Shape m N X Y) (p : 2 ≤ s) (v : X.n ≤ u+1) (t : n ≤ N) :
    (X.t:ℝ)*Y.t + WideChoice.tariff s X.n X.t + WideChoice.tariff s Y.n Y.t +
      Pool.work s X Y n ≤ factor s * amount (s-1) m N u := by
  have b := h.le
  have d := h.rows
  have l := h.short
  have a := h.pos
  have ht : X.t*Y.t ≤ 64*(m*N) := (Nat.mul_le_mul d h.cols).trans (by nlinarith)
  have q : n*(X.n+X.n) ≤ 8*(m*N) := (Nat.mul_le_mul t l).trans (by nlinarith)
  have r : (X.t:ℝ)*Y.t ≤ 64*((m:ℝ)*N) := by exact_mod_cast ht
  have j : (n:ℝ)*((X.n+X.n:ℕ):ℝ) ≤ 8*((m:ℝ)*N) := by exact_mod_cast q
  have z : ((X.n+X.n:ℕ):ℝ)^s ≤ 8*(6:ℝ)^(s-1) * amount (s-1) m N u := by
    rw [← linear_total (by linarith : 1 ≤ s),mul_comm]
    simpa using scale a (show 0 ≤ s-1 by linarith) v (show X.n+X.n ≤ 8*N by omega)
  have a₁ := plain (by linarith : 1 ≤ s) a v (show X.t ≤ 8*N by omega)
  have a₂ := plain (by linarith : 1 ≤ s) a v h.cols
  rw [Pool.work,h.same,factor]
  linarith only [a₁,a₂,r,j,z,enough (s-1) m N u]

/-! Allow for the Boolean mask over all original and virtual identifiers, as well as every occupied row and column. -/
def own (s : ℝ) (m N u : ℕ) := factor s * amount (s-1) m N u

theorem room (s : ℝ) (m N u : ℕ) : 136*((m:ℝ)*N) ≤ own s m N u := by
  unfold own
  exact mul_le_mul (factor_low s) (enough ..) (by positivity)
    ((show (0:ℝ) ≤ 136 by norm_num).trans (factor_low s))

theorem small (s : ℝ) (u : ℕ) (b : n ≤ 136*(m*N)) :
    (n:ℝ) ≤ own s m N u :=
  (by exact_mod_cast b : (n:ℝ) ≤ 136*((m:ℝ)*N)).trans (room ..)

theorem budget (s : ℝ) (u : ℕ) (p : 0 < m) (w : m ≤ N) :
    1 ≤ own s m N u := by
  have a := p.trans_le w
  simpa using small s u (m:=m) (N:=N) (n:=1) (Nat.succ_le_of_lt (by positivity))

theorem Shape.mask (h : Shape m N X Y) (c : n ≤ N) (s : ℝ) (u : ℕ) :
    (n:ℝ)*((X.n:ℝ)+1) ≤ own s m N u := by
  have p := h.pos
  have q := h.short
  have r : n*(X.n+1) ≤ 136*(m*N) :=
    (Nat.mul_le_mul c (show X.n+1 ≤ 9*m by omega)).trans
      (by nlinarith [Nat.zero_le (m*N)])
  exact_mod_cast small s u r

end NR53.Recovery.Upper
