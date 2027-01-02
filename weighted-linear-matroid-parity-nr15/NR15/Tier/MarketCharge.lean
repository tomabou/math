import NR15.Tier.MarketBudget

/-! A common charge per physical address plus one charge per
original real pair. This envelope serves both variable-length
iterations, over solvers and over products. -/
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

def load (j : ℕ) := pairs (hand d.t.pairs d.book j)
def allot (j : ℕ) := d.rate α β * (d.load j + (1:ℝ))

theorem payload (j : ℕ) : d.load j =
    ∑ i : Fin d.t.pairs, if Market.mark d.book i.val = j then 1 else 0 := by
  let f := put d.t.pairs d.book j
  have b : univ.image f = univ.filter (fun i : Fin d.t.pairs => Market.mark d.book i.val = j) := by
    ext i
    simp only [mem_filter,mem_univ,true_and,mem_image]
    exact (Gather.valid d.t.pairs (Market.mark d.book) d.book.1 j).onto i
  have u := congrArg Finset.card b
  rw [card_image_of_injective _ f.injective,card_univ,Fintype.card_fin,
    card_filter] at u
  exact u

theorem sum_payload : ∑ j ∈ range d.n, d.load j = d.t.pairs := by
  simp only [d.payload]
  rw [sum_comm]
  have h (i : Fin d.t.pairs) : Market.mark d.book i.val < d.n := by
    have u : Market.mark d.book i.val = key (d.O i) := d.correct.owner d.c i
    rw [u]
    exact (pivot _).isLt
  simp [h]

theorem active (j : ℕ) (l : j < d.n) :
    0 < d.load j ↔ ∃ i : d.J, key i = j := by
  constructor
  · intro m
    obtain ⟨k,u⟩ := (d.correct.real d.c ⟨j,l⟩).mp m
    exact ⟨k,congrArg Fin.val u⟩
  rintro ⟨i,rfl⟩
  exact d.correct.nonempty d.c i

variable (h : 3/2 ≤ σ)
include h

theorem allot_one (j : ℕ) : 1 ≤ d.allot α β j :=
  one_le_mul_of_one_le_of_one_le (d.rate_one α β h) (le_add_of_nonneg_left (by positivity))

theorem allot_sum : ∑ j ∈ range d.n, d.allot α β j ≤ d.bill α β := by
  simp only [allot,← mul_sum,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,mul_one,
    ← Nat.cast_sum,d.sum_payload]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast (show d.t.pairs+d.n ≤ d.N₀ by unfold N₀;omega))
    (zero_le_one.trans (d.rate_one α β h))

theorem cover (i : d.J) :
    (d.localize i).fee α β ≤ 31795*d.allot α β (key i) := by
  have g := (d.limit i).cover h (d.localize i).repaired
    (d:=degree α β) (k:=α.degree) (m:=β.degree)
    (by unfold degree;omega) (by unfold degree;omega) (by unfold degree;omega)
  refine g.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
    (zero_le_one.trans (d.rate_one α β h))

theorem column_charge (i : d.J) :
    actionTime (d.box i) (d.black α β) ≤ 30634*d.allot α β (key i) := by
  have g := (d.limit i).quarter (D:=d.black α β) (by have := d.shallow α β;have := d.ht;omega)
  refine g.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  exact mul_le_mul (d.low α β h) (le_add_of_nonneg_right zero_le_one)
    (by positivity) (zero_le_one.trans (d.rate_one α β h))

theorem panel_charge :
    Panel.rate (d.black α β) d.R₀ d.n ≤ 2*d.bill α β := by
  have b : (d.black α β:ℝ)+d.R₀ ≤ 2*d.R₀ := by
    exact_mod_cast (show d.black α β+d.R₀ ≤ 2*d.R₀ by have := d.shallow α β;have := d.ht;omega)
  have v : (d.n:ℝ)+d.R₀ ≤ d.N₀ := by
    exact_mod_cast (show d.n+d.R₀ ≤ d.N₀ by unfold N₀;omega)
  have r : (d.R₀:ℝ)^(3/2:ℝ) = d.R₀*(d.R₀:ℝ)^(1/2:ℝ) := by
    rw [show (3/2:ℝ) = 1 + 1/2 by norm_num,
      Real.rpow_add (by have := d.r1;linarith : (0:ℝ)<d.R₀),Real.rpow_one]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul b v (by positivity) (by positivity))
    (show 0 ≤ (d.R₀:ℝ)^(1/2:ℝ) by positivity)).trans ?_
  have l := d.low α β h
  rw [r] at l
  unfold bill
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right l
    (Nat.cast_nonneg (α:=ℝ) d.N₀)) (by norm_num : (0:ℝ) ≤ 2))
  exact le_of_eq (by ring)

end Desk
end NR15.Tier.Market
