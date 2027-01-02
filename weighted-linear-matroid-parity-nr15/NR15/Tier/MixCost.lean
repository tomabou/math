import NR15.Tier.MixPassage
/-! Work for a full scan of the contact calculations. Empty and
deferred lists pay only for reading their addresses. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Market
open NR53 NR53.Phys NR53.Wedge NR53.Wedge.Recover NR53.Branched
open NR53.Front Finset Matrix NR53.Skew NR53.Skew.Hubs Classical
open NR15.Root.Tags NR15.Tier.Deal NR15.Digit
open NR15.Tier.Wire.Reader (Image run cabinet)
variable {F : Type} [Field F] [DecidableEq F] {σ : ℝ}
open NR15.Flag.Ordered NR15.Root

namespace Passage
variable (a : Passage F) (θ δ : ℝ)

def load (j : ℕ) :=
  if doIt a j then (list a j).1 + rack (x a j) else 0
def units (j : ℕ) := (D a + R a) * load a j

def work (j : ℕ) : ℝ := 1 + (↑(2*pairs (x a j):ℕ):ℝ) + units a j*Thin.rate (R a) θ δ
def total (N R : ℕ) (θ δ : ℝ) : ℝ := (N:ℝ)*R*Thin.rate R θ δ

structure Valid (a : Passage F) (N : ℕ) (θ : ℝ) : Prop where
  scale : 1 < R a
  high : R a ≤ N
  width : n a ≤ N
  lines : ∑ j ∈ range (n a), 2*pairs (x a j) ≤ 2*N
  space : ∑ j ∈ range (n a), units a j ≤ 128*N*R a
  ready : ∀ j, j < n a → doIt a j = true →
    Thin.Fits (R a) (rack (x a j)) θ ∧ (palette (s a j)).1.1 ≤ rack (x a j)

theorem factor_one {R : ℕ} (h : 1 < R) (p : 0 < δ) : 1 ≤ Thin.rate R θ δ := by
  have e : (1:ℝ) ≤ (R:ℝ)^(θ^2/4+δ) :=
    Real.one_le_rpow (Nat.one_le_cast.mpr h.le) (by positivity)
  have b : (1:ℝ) ≤ logFactor R := by exact_mod_cast logFactor_pos _
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) e) b

theorem total_le {R N : ℕ} (h : 1 < R) (p : 0 < δ) :
    (N:ℝ)*R ≤ total N R θ δ :=
  le_mul_of_one_le_right (by positivity) (factor_one θ δ h p)

theorem covered {R N n : ℕ} (h : 1 < R) (p : 0 < δ) (v : n ≤ N) :
    (n:ℝ) ≤ total N R θ δ :=
  (Nat.cast_le.mpr v).trans ((le_mul_of_one_le_right (by positivity)
    (Nat.one_le_cast.mpr h.le)).trans (total_le θ δ h p))

theorem budget {R N : ℕ} (h : 1 < R) (p : 0 < δ) (v : R ≤ N) :
    1 ≤ total N R θ δ :=
  (Nat.one_le_cast.mpr h.le).trans (covered θ δ h p v)

theorem work_one (j : ℕ) : 1 ≤ work a θ δ j := by
  have r : 0 ≤ Thin.rate (R a) θ δ := by unfold Thin.rate; positivity
  unfold work
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)

theorem lines_le (j : ℕ) : (↑(2*pairs (x a j):ℕ):ℝ) ≤ work a θ δ j := by
  have r : 0 ≤ Thin.rate (R a) θ δ := by unfold Thin.rate; positivity
  unfold work
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_left (by positivity)) (by positivity)

theorem charge_le (j : ℕ) (h : doIt a j = true) :
    Thin.charge (ticket a j) θ δ ≤ work a θ δ j := by
  have t : Thin.charge (ticket a j) θ δ = units a j*Thin.rate (R a) θ δ := by
    rw [units,load,ite_eq_left h,Nat.cast_mul,Nat.cast_add,Nat.cast_add]
    rfl
  rw [t]
  exact le_add_of_nonneg_left (by positivity)

theorem sum_le {N : ℕ} (q : Valid a N θ) (p : 0 < δ) :
    ∑ j ∈ range (n a), work a θ δ j ≤ 131 * total N (R a) θ δ := by
  have e := covered θ δ q.scale p q.width
  have v : (↑(∑ j ∈ range (n a), 2*pairs (x a j)):ℝ) ≤ 2 * total N (R a) θ δ := by
    have l := Nat.cast_le (α:=ℝ) |>.mpr q.lines
    rw [Nat.cast_mul,Nat.cast_ofNat] at l
    exact l.trans (mul_le_mul_of_nonneg_left (covered θ δ q.scale p le_rfl) (by norm_num))
  have t : (↑(∑ j ∈ range (n a), units a j):ℝ) * Thin.rate (R a) θ δ ≤
      128 * total N (R a) θ δ := by
    have l := Nat.cast_le (α:=ℝ) |>.mpr q.space
    push_cast at l
    rw [Nat.cast_sum]
    exact (mul_le_mul_of_nonneg_right l
      (show 0 ≤ Thin.rate (R a) θ δ by unfold Thin.rate; positivity)).trans_eq
        (by unfold total;ring)
  simp only [work,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,mul_one,
    ← sum_mul,← Nat.cast_sum]
  linarith

end Passage
end NR15.Tier.Market
