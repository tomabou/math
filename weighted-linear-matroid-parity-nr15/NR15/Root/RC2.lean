import NR15.Root.Movement
import NR15.Cost.Call

/-! RC2 for the integral gate used in NR15.Cost. The final payment is
the number of real pairs, not the sum over intermediate supports. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Slots
open NR53 Finset Real NR15.Cost
variable {F I J M : Type} [Field F] [AddCommGroup M] [Module F M]
  [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I] {Y : J → Type}
  {a b c : ∀ i, Y i} {u : ∀ i, Y i → M} {rank : ∀ i, Y i → ℕ} {g G z Z : ℕ}
  {H W : Finset J} {owner : I → J} {L : ∀ i, Y i → Finset I} {raw : J → Finset I → M}
  {mass : J → ℕ} {d R C t : ℕ}

def thin (mass : J → ℕ) (t : ℕ) := univ.filter fun i => mass i ≤ t

theorem bulky (mass : J → ℕ) (t : ℕ) :
    (univ \ thin mass t).card * t ≤ ∑ i, mass i := by
  calc
    _ = ∑ _i ∈ univ \ thin mass t, t := by simp
    _ ≤ ∑ i ∈ univ \ thin mass t, mass i := by
      refine sum_le_sum fun i h => ?_
      exact le_of_lt (lt_of_not_ge fun e =>
        (mem_sdiff.mp h).2 (mem_filter.mpr ⟨mem_univ i,e⟩))
    _ ≤ _ := sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)

theorem heavy_charge (d : ℕ) (hr : 0 < R) (hg : 0 < G) (gr : G ≤ 2*R)
    (budget : ∑ i, mass i ≤ C * R) :
    √(R:ℝ) * (G * ((univ \ thin mass (gate d R G)).card:ℝ)) ≤
      4*C*rootRate d 0 R G := by
  let a := (univ \ thin mass (gate d R G)).card
  have p : (0:ℝ) < gate d R G := by exact_mod_cast gate_pos hr hg
  have q : (a:ℝ) * gate d R G ≤ C * (R:ℝ) := by
    exact_mod_cast (bulky mass (gate d R G)).trans budget
  have r := (le_div_iff₀ p).mpr q
  calc
    _ ≤ √(R:ℝ) * (G * (C*R / (gate d R G:ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left r (by positivity)) (by positivity)
    _ = C * (√(R:ℝ) * (G*R / (gate d R G:ℝ))) := by ring
    _ ≤ C * (4 * rootRate d 0 R G) :=
      mul_le_mul_of_nonneg_left (big_charge d hr hg gr) (by positivity)
    _ = _ := by ring

theorem rc2 (hr : 0 < R) (hg : 0 < G) (gr : G ≤ 2*R) (cap : g ≤ G)
    (budget : ∑ i, mass i ≤ C * R)
    (dict : Dictionary F owner raw u L rank)
    (weights : ∀ i ∈ thin mass (gate d R G), ∀ y, rank i y = (L i y).card)
    (h : Walk rank (thin mass (gate d R G)) a b g W z Z) :
    √(R:ℝ)*Z ≤ √(R:ℝ)*(join owner L b).card + 4*C*rootRate d 0 R G := by
  have n := h.volume.trans (Nat.add_le_add
    (h.weighted dict weights) (Nat.mul_le_mul_right _ cap))
  calc
    _ ≤ √(R:ℝ)*((join owner L b).card +
        G * ((univ \ thin mass (gate d R G)).card:ℝ)) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast n) (by positivity)
    _ ≤ _ := by
      rw [mul_add]
      exact add_le_add_right (heavy_charge d hr hg gr budget) _

theorem rc3 (hr : 0 < R) (hg : 0 < G) (gr : G ≤ 2*R) (cap : g ≤ G)
    (budget : ∑ i, mass i ≤ C * R)
    (dict : Dictionary F owner raw u L rank)
    (weights : ∀ i ∈ thin mass (selectGate d R G), ∀ y, rank i y = (L i y).card)
    (h : Walk rank (thin mass (selectGate d R G)) a b g W z Z)
    (big : R ≤ G^5) :
    R*√(G:ℝ) + √(R:ℝ)*Z ≤ (1+4*C)*rootRate d 0 R G + √(R:ℝ)*(join owner L b).card := by
  have lo := big.trans (Nat.pow_le_pow_right hg (by decide : 5 ≤ 8))
  simp only [selectGate,if_neg lo.not_gt,if_neg big.not_gt] at h weights
  have m := rc2 hr hg gr cap budget dict weights h
  have k := rate_setup d G hr (le_refl (0:ℝ))
  linarith

end NR15.Root.Slots
