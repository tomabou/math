import NR15.Tier.MarketRecover
import NR53.HeightFactor
import NR15.Digit.Scale
/-! Remove all internal dimensions from the bound. The one
additional hypothesis records the logarithmic height of the
actual piles. It follows immediately from the restart estimates. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Market
open NR53 NR53.Phys NR53.Wedge NR53.Wedge.Recover NR53.Branched
open NR53.Front Finset Matrix NR53.Skew NR53.Skew.Hubs Classical
open NR15.Root.Tags NR15.Tier.Deal NR15.Digit
open NR15.Tier.Wire.Reader (Image run cabinet)
variable {F : Type} [Field F] [DecidableEq F] {σ : ℝ}
open NR53.Phys.Bands NR53.Phys.Bands.Level
open NR53.Phys.Bands.Level.Print (search search_pos)
namespace Desk
variable (d : Desk F) (α : Passes F σ) (β : SignedTerminal.Solver α)

def Short (k : ℕ) :=
  logFactor (heightSum d.startAt) ≤ k*logFactor (d.t.pairs+d.t.rows)

theorem sum_eq : heightSum (cabinet (warehouse d.x)) = heightSum d.startAt := by
  unfold heightSum totalN
  apply sum_congr rfl
  intro i _
  exact (Wire.Reader.piles_same (x:=d.startAt) rfl i).height.symm

theorem short_of {N j q c : ℕ}
    (a : Restart.Short (warehouse d.x) (j*Rounds.increment q))
    (u : d.n ≤ N) (b : j ≤ N) (l : q ≤ N) (v : N ≤ c*(d.t.pairs+d.t.rows)) :
    d.Short (8*(c+1)) := by
  have h : (warehouse d.x).1.1.1.1.1 ≤ N := d.physical.le.trans u
  exact (logFactor_mono (Nat.le_succ _)).trans ((Rounds.depth_log a h b l).trans
    (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (logFactor_scale v)))

theorem dimensions :
    d.R₀ ≤ 48*d.t.rows ∧ d.N₀ ≤ 48*d.t.pairs := by
  have a : Digit.height d.x ≤ 2*d.t.rows := d.opened.rows
  have b : d.n ≤ 2*(d.t.pairs+d.t.rows) := d.physical.ge.trans d.opened.span
  have c : d.t.rows ≤ 2*d.t.pairs := by
    have := d.t.bounds.1
    unfold Stage.rows Stage.pairs
    omega
  have := d.t.bounds.2.1
  unfold N₀
  rw [d.R_eq]
  omega

theorem outer_dimensions :
    d.R₀ ≤ 288*d.t.x.rows ∧ d.N₀ ≤ 288*d.t.x.pairs := by
  have a := d.dimensions
  have u := d.t.bounds
  omega

variable {k : ℕ}

theorem search_nat (g : d.Short k) :
    logFactor (heightSum d.startAt+1) ≤ 3*(k+1)*logFactor (d.N₀+d.R₀) := by
  have a : d.t.pairs+d.t.rows ≤ d.N₀+d.R₀ := by unfold N₀;omega
  have w := (show logFactor (heightSum d.startAt) ≤ k*logFactor (d.t.pairs+d.t.rows) from g).trans
    (Nat.mul_le_mul_left _ (logFactor_mono a))
  rw [mul_assoc]
  by_cases e : heightSum d.startAt = 0
  · rw [e]
    have b := Nat.le_mul_of_pos_left (logFactor (d.N₀+d.R₀)) (Nat.succ_pos k)
    have := logFactor_pos (d.N₀+d.R₀)
    exact le_trans (show logFactor 1 ≤ 3 by decide) (Nat.le_mul_of_pos_right _ (this.trans b))
  exact (logFactor_scale (show heightSum d.startAt + 1 ≤ 2*heightSum d.startAt by omega)).trans
    (Nat.mul_le_mul_left _ (w.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))))

theorem search_le (g : d.Short k) :
    d.S₀ ≤ (↑(3*(k+1):ℕ):ℝ)*(logFactor (d.N₀+d.R₀):ℝ)^(degree α β) := by
  unfold S₀ search
  rw [d.sum_eq]
  have u := d.search_nat g
  refine le_trans (Nat.cast_le (α:=ℝ) |>.mpr u) ?_
  rw [Nat.cast_mul]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact le_self_pow₀ (by exact_mod_cast logFactor_pos _) (by unfold degree;omega)

theorem internal (g : d.Short k) :
    d.bill α β ≤ (↑(1+3*(k+1):ℕ):ℝ)*Digit.rate σ (degree α β) d.R₀ d.N₀ := by
  have a := d.search_le α β g
  unfold bill rate Deal.ratio Digit.rate
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add_right a _) (by positivity : 0 ≤ (d.R₀:ℝ)^σ))
    (Nat.cast_nonneg (α:=ℝ) d.N₀)).trans ?_
  exact le_of_eq (by push_cast;ring)

variable (h : 3/2 ≤ σ)
include h

theorem adjust {r p C : ℕ} (g : d.Short k) (e : d.R₀ ≤ C*r) (u : d.N₀ ≤ C*p) :
    d.bill α β ≤ (↑((1+3*(k+1))*Digit.scale σ C (degree α β):ℕ):ℝ) *
      Digit.rate σ (degree α β) r p := by
  rw [Nat.cast_mul,mul_assoc]
  exact (d.internal α β g).trans (mul_le_mul_of_nonneg_left
    (Digit.rate_le _ (by linarith) e u) (by positivity))

end Desk
end NR15.Tier.Market
