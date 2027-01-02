import NR15.Tier.NarrowCells
import NR15.Tier.MarketScale
/-! Uniform cost with the threshold and ambient rank separated.
A zero threshold is allowed. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Market
open NR53 NR53.Phys NR53.Wedge NR53.Wedge.Recover NR53.Branched
open NR53.Front Finset Matrix NR53.Skew NR53.Skew.Hubs Classical
open NR15.Root.Tags NR15.Tier.Deal NR15.Digit
open NR15.Tier.Wire.Reader (Image run cabinet)
variable {F : Type} [Field F] [DecidableEq F] {σ : ℝ}
namespace Narrow
variable (a : Narrow F) (α : Passes F σ) (β : SignedTerminal.Solver α)

def tariff (σ : ℝ) (d r p g : ℕ) :=
  ((g:ℝ)^σ + r)*p * (logFactor (p+r):ℝ)^d

variable {k r p C : ℕ}

theorem tariff_mono {r₁ p₁ g : ℕ} (d : ℕ) (h : 0 ≤ σ) (u : r₁ ≤ C*r) (v : p₁ ≤ C*p) :
    tariff σ d r₁ p₁ g ≤ (↑((C+1)*C*(C+1)^d:ℕ):ℝ) * tariff σ d r p g := by
  have l : (logFactor (p₁+r₁):ℝ)^d ≤ (↑(C+1:ℕ):ℝ)^d * (logFactor (p+r):ℝ)^d := by
    exact_mod_cast Digit.limit_le d u v
  have w : (p₁:ℝ) ≤ (C:ℝ)*p := by exact_mod_cast v
  have q : (g:ℝ)^σ + r₁ ≤ (↑(C+1:ℕ):ℝ) * ((g:ℝ)^σ + r) := by
    rw [mul_add]
    exact add_le_add (le_mul_of_one_le_left (by positivity) (by simp))
      (by exact_mod_cast (u.trans (Nat.mul_le_mul_right _ (Nat.le_succ C))))
  unfold tariff
  refine (mul_le_mul (mul_le_mul q w (by positivity) (by positivity)) l
    (by positivity) (by positivity)).trans ?_
  exact le_of_eq (by push_cast;ring)

theorem cap_le (h : 0 ≤ σ) :
    (a.cap:ℝ)^σ ≤ (2:ℝ)^σ * ((a.gate:ℝ)^σ + a.d.R₀) := by
  by_cases e : a.gate = 0
  · have m : (a.cap:ℝ) ≤ 1 := by exact_mod_cast
      ((min_le_left _ _ : a.cap ≤ a.gate+1).trans_eq (by rw [e]))
    exact (Real.rpow_le_rpow (by positivity) (m.trans (by norm_num)) h).trans
      (le_mul_of_one_le_right (by positivity)
        (a.d.r1.trans (le_add_of_nonneg_left (by positivity))))
  have m : a.cap ≤ 2*a.gate := (min_le_left _ _ : a.cap ≤ a.gate+1).trans (by omega)
  have w : (a.cap:ℝ) ≤ 2*a.gate := by exact_mod_cast m
  apply le_trans (Real.rpow_le_rpow (by positivity) w h)
  rw [Real.mul_rpow (by positivity) (by positivity)]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)

def factor (σ : ℝ) (k : ℕ) := ⌈((2:ℝ)^σ+1) * (1+↑(3*(k+1):ℕ))⌉₊

theorem internal (h : 0 ≤ σ) (q : a.d.Short k) :
    a.bill α β ≤ (factor σ k:ℝ)*tariff σ (Desk.degree α β) a.d.R₀ a.d.N₀ a.gate := by
  let L := (logFactor (a.d.N₀+a.d.R₀):ℝ)^(Desk.degree α β)
  let A := (a.gate:ℝ)^σ + a.d.R₀
  let K : ℝ := ↑(3*(k+1):ℕ)
  have u : a.d.S₀ ≤ K * L := a.d.search_le α β q
  have v : (logFactor (a.d.N₀+a.cap):ℝ)^(Desk.degree α β) ≤ L :=
    pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr
      (logFactor_mono (Nat.add_le_add_left (min_le_right ..) _))) _
  have s := a.d.s1
  have z : a.rate α β ≤ (2:ℝ)^σ * A * (L+K*L) + A * (L+K*L) :=
    add_le_add (mul_le_mul (a.cap_le h) (add_le_add v u) (by positivity) (by positivity))
      (mul_le_mul (le_add_of_nonneg_left (by positivity))
        (u.trans (le_add_of_nonneg_left (by positivity))) (by positivity) (by positivity))
  refine (mul_le_mul_of_nonneg_right z (Nat.cast_nonneg (α:=ℝ) a.d.N₀)).trans ?_
  change _ ≤ (factor σ k:ℝ) * (A*a.d.N₀*L)
  unfold factor
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity))
  dsimp only [K]
  exact le_of_eq (by ring)

theorem adjust (h : 0 ≤ σ) (q : a.d.Short k) (u : a.d.R₀ ≤ C*r) (v : a.d.N₀ ≤ C*p) :
    a.bill α β ≤ (↑((factor σ k)*((C+1)*C*(C+1)^(Desk.degree α β)):ℕ):ℝ) *
      tariff σ (Desk.degree α β) r p a.gate := by
  rw [Nat.cast_mul,mul_assoc]
  exact (a.internal α β h q).trans
    (mul_le_mul_of_nonneg_left (tariff_mono _ h u v) (by positivity))

end Narrow
end NR15.Tier.Market

