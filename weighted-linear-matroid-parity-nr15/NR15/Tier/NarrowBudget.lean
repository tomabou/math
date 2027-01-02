import NR15.Tier.Narrow
/-! Each physical address pays a linear scan of the directory.
Each real pair pays for the recursive solve at the capped rank. -/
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

def cap := min (a.gate+1) a.d.R₀
def rate := ratio σ (Desk.degree α β) a.cap a.d.N₀ a.d.S₀ + a.d.R₀ * a.d.S₀
def bill := a.rate α β * a.d.N₀
def allot (k : ℕ) := a.rate α β * (a.d.load k + (1:ℝ))
abbrev lag := a.d.lag α
abbrev pay (a : Narrow F) := a.bill α β

theorem local_bound {i : a.J} (b : a.Small i) : rows (a.d.box i)+1 ≤ a.cap :=
  le_min (Nat.succ_le_succ b) (a.d.limit i).bound

theorem scan : a.d.R₀ * a.d.S₀ ≤ a.rate α β := by
  have := a.d.s1
  exact le_add_of_nonneg_left (by unfold Deal.ratio;positivity)

theorem rate_R : (a.d.R₀:ℝ) ≤ a.rate α β :=
  (le_mul_of_one_le_right (by positivity) a.d.s1).trans (a.scan α β)
theorem rate_one : 1 ≤ a.rate α β := a.d.r1.trans (a.rate_R α β)

theorem budget : Budget (pay α β) :=
  fun a => one_le_mul_of_one_le_of_one_le (a.rate_one α β) a.d.n1

theorem covers {i : ℕ} (l : i ≤ a.d.N₀) : (i:ℝ) ≤ a.bill α β :=
  (Nat.cast_le.mpr l).trans (le_mul_of_one_le_left (by positivity) (a.rate_one α β))

theorem area {m n : ℕ} (b : m ≤ a.d.R₀) (c : n ≤ a.d.N₀) :
    (m:ℝ)*n ≤ a.bill α β :=
  mul_le_mul ((Nat.cast_le.mpr b).trans (a.rate_R α β))
    (Nat.cast_le.mpr c) (by positivity) (zero_le_one.trans (a.rate_one α β))

theorem first_cost : Wire.Reader.intake a.X ≤ a.bill α β := by
  change (a.d.R₀:ℝ) * (↑(a.d.R₀ + Digit.width a.d.x:ℕ):ℝ) * a.d.S₀ ≤ _
  rw [mul_right_comm]
  exact mul_le_mul (a.scan α β)
    (Nat.cast_le.mpr (by rw [a.d.physical];unfold Desk.N₀;omega)) (by positivity)
    (zero_le_one.trans (a.rate_one α β))

theorem allot_one (j : ℕ) : 1 ≤ a.allot α β j :=
  one_le_mul_of_one_le_of_one_le (a.rate_one α β) (le_add_of_nonneg_left (by positivity))

theorem allot_sum : ∑ j ∈ range a.n, a.allot α β j ≤ a.bill α β := by
  simp only [allot,← mul_sum,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,mul_one,
    ← Nat.cast_sum,n,a.d.sum_payload]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast
    (show a.d.t.pairs+a.d.n ≤ a.d.N₀ by unfold Desk.N₀;omega)) (zero_le_one.trans (a.rate_one α β))

theorem cover (h : 3/2 ≤ σ) {i : a.J} (u : a.Small i) :
    (a.d.localize i).fee α β ≤ 31795*a.allot α β (key i) :=
  (a.d.limit i).local_cost (a.local_bound u) h (a.d.localize i).repaired
    (d:=Desk.degree α β) (k:=α.degree) (m:=β.degree)
    (by unfold Desk.degree;omega) (by unfold Desk.degree;omega) (by unfold Desk.degree;omega)

end Narrow
end NR15.Tier.Market

