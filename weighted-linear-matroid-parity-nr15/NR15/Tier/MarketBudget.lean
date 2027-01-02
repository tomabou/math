import NR15.Tier.MarketDecode
import NR15.Tier.CellPay
import NR15.Tier.WirePay
/-! Work and delay envelopes for the whole read, including all
local calls. The logarithm of the depth remains explicit. -/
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

abbrev startAt := start (warehouse d.x) 0
abbrev R₀ := Wire.Reader.bound d.startAt
abbrev N₀ := d.R₀ + d.n + d.t.pairs + d.t.rows
abbrev S₀ := search (cabinet (warehouse d.x))
def degree := α.degree + β.degree + 5
def rate := ratio σ (degree α β) d.R₀ d.N₀ d.S₀
def bill := d.rate α β * d.N₀
def lag := Digit.lag α.delay d.R₀ d.N₀

theorem sound : Sound d.n (cabinet (warehouse d.x)) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,v,_⟩ := d.shelved
  exact v.sound

theorem R_eq : d.R₀ = 6*Digit.height d.x + 4 := rfl

theorem limit (i : d.J) : Limit (d.box i) d.R₀ d.N₀ d.S₀ := by
  refine ⟨d.correct.nonempty d.c i,?_,?_,?_,le_rfl⟩
  · have := d.rows_small i
    rw [d.R_eq]
    omega
  · have := d.pairs_small i
    unfold N₀
    omega
  have h := Wire.Reader.tall_le d.sound
  change Digit.height d.x + (Deal.file (d.box i)).1 + 1 ≤ d.R₀ at h
  omega

theorem r1 : 1 ≤ (d.R₀:ℝ) := by exact_mod_cast (show 1 ≤ d.R₀ by rw [d.R_eq];omega)
theorem s1 : 1 ≤ d.S₀ := search_pos _
theorem ht : Digit.height d.x + 1 ≤ d.R₀ := by rw [d.R_eq];omega
theorem rN : d.R₀ ≤ d.N₀ := by unfold N₀;omega
theorem pN : d.t.pairs ≤ d.N₀ := by unfold N₀;omega
theorem rowN : d.t.rows ≤ d.N₀ := by unfold N₀;omega
theorem nN : d.n ≤ d.N₀ := by unfold N₀;omega
theorem n1 : 1 ≤ (d.N₀:ℝ) := d.r1.trans (Nat.cast_le.mpr d.rN)

variable (h : 3/2 ≤ σ)
include h

theorem min_rate : (d.R₀:ℝ)^(3/2:ℝ)*d.S₀ ≤ d.rate α β :=
  mul_le_mul (Real.rpow_le_rpow_of_exponent_le d.r1 h)
    (le_add_of_nonneg_left (by positivity)) (zero_le_one.trans d.s1) (by positivity)

theorem low : (d.R₀:ℝ)^(3/2:ℝ) ≤ d.rate α β :=
  (le_mul_of_one_le_right (by positivity) d.s1).trans (d.min_rate α β h)

theorem rate_R : (d.R₀:ℝ) ≤ d.rate α β :=
  (Real.self_le_rpow_of_one_le d.r1 (by norm_num)).trans (d.low α β h)

theorem rate_one : 1 ≤ d.rate α β := d.r1.trans (d.rate_R α β h)

theorem budget : Budget (fun d : Desk F => d.bill α β) := fun d =>
  one_le_mul_of_one_le_of_one_le (d.rate_one α β h) d.n1

theorem roomN : (d.N₀:ℝ) ≤ d.bill α β :=
  le_mul_of_one_le_left (by positivity) (d.rate_one α β h)

theorem covers {i : ℕ} (l : i ≤ d.N₀) : (i:ℝ) ≤ d.bill α β :=
  (Nat.cast_le.mpr l).trans (d.roomN α β h)

theorem area {m n : ℕ} (b : m ≤ d.R₀) (c : n ≤ d.N₀) :
    (m:ℝ)*n ≤ d.bill α β := mul_le_mul ((Nat.cast_le.mpr b).trans (d.rate_R α β h))
      (Nat.cast_le.mpr c) (by positivity) (zero_le_one.trans (d.rate_one α β h))

theorem first_cost : Wire.Reader.bill d.startAt ≤ d.bill α β := by
  rw [← Wire.Reader.equal_bill]
  change wideTime (5/2) d.R₀ (d.R₀ + Digit.width d.x) * d.S₀ ≤ _
  unfold wideTime bill
  rw [mul_right_comm,show (5/2-1:ℝ) = 3/2 by norm_num]
  exact mul_le_mul (d.min_rate α β h)
    (Nat.cast_le.mpr (by rw [d.physical];unfold N₀;omega)) (by positivity)
    (zero_le_one.trans (d.rate_one α β h))

end Desk
end NR15.Tier.Market
