import NR15.Root.HighMenu
import NR15.Root.HighSetup

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 NR53.Branched Finset NR15.Tier NR15.Tier.Market NR15.Digit NR15.Flag.Aux.Epoch
open scoped Classical

namespace Glide
open NR15.Flag NR53.Forest NR53.Phys NR53.Phys.Uncut
variable {F : Type} [Field F] [DecidableEq F]

variable {t : Stage F} {x : Digit.Frame F} {G : Parts t x} {f : Fin (width t x) → ℕ}
    {s : Search.Labels} {K : Grid F} {p : Mouth.Scale}
local notation "S" => Snapshot.live (t.read x)
local notation "D" => Snapshot.dual (t.read x)
local notation "B" => Snapshot.chosen (t.read x)
local notation "W" => markedCost t.charge (Snapshot.marks (t.read x))
local notation "A" => t.array.matrix

def scale (t : Stage F) (x : Digit.Frame F) (j : ℕ) : Mouth.Scale :=
  ((wide t,high t),Digit.height x,2*wide t*threshold t j)

variable {j : ℕ}

theorem total_volume (a : Consent.Active t x) :
    Mouth.mass (scale t x j) (Set.univ : Set (Fin (Digit.width x))) ≤ 10*wide t*t.rows := by
  let n := Digit.width x
  have u : ∑ i : Fin n, (if i.val < Digit.height x then wide t else 0) ≤ Digit.height x * wide t := by
    rw [←sum_filter,sum_const,smul_eq_mul]
    apply Nat.mul_le_mul_right
    let b := (univ : Finset (Fin n)).filter (fun i => i.val < Digit.height x)
    have y : b.image Fin.val ⊆ range (Digit.height x) := by
      intro k h
      obtain ⟨i,e,rfl⟩ := mem_image.mp h
      exact mem_range.mpr (mem_filter.mp e).2
    have z := card_le_card y
    rw [card_image_of_injective _ Fin.val_injective,card_range] at z
    exact z
  have q (i : Fin (Digit.width x)) : Balance.val (scale t x j) i =
      (if i.val < Digit.height x then wide t else 0) + 2*high t := by
    simp only [Balance.val,Mouth.value,scale]
    by_cases h : i.val < Digit.height x <;> simp only [h,ite_true,ite_false,zero_add] <;> rfl
  rw [←Balance.total_flag,Balance.total]
  simp only [Balance.flag,Set.mem_univ,ite_true,mul_one,q]
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  have a₁ := Nat.mul_le_mul_right (wide t) a.stored.rows
  have a₂ := Nat.mul_le_mul_right (2*high t) a.stored.span
  have z : 2*(t.pairs+t.rows)*(2*high t) ≤ 8*wide t*t.rows := by
    have d := Nat.mul_le_mul_left (t.pairs+t.rows) (show t.rows+1 ≤ 2*t.rows from by
      have := t.bounds;omega)
    unfold high wide
    nlinarith
  change Digit.height x * wide t ≤ 2*t.rows*wide t at a₁
  change Digit.width x * (2*high t) ≤ 2*(t.pairs+t.rows)*(2*high t) at a₂
  dsimp only [n] at u
  linarith only [u,a₁,a₂,z]

theorem cutoff (big : 4096*h₀ t < (S).card) :
    2*((scale t x j).1.1 + 2*(scale t x j).1.2) ≤ (scale t x j).2.2 := by
  have y : (S).card ≤ t.rows := by simpa using card_le_univ S
  have g := h₀_pos t
  have z := h₀_lower t
  have h : 3 ≤ threshold t j := by unfold threshold;nlinarith
  have := Nat.mul_le_mul_left (wide t) h
  have := high_le t
  change 2*(wide t + 2*high t) ≤ 2*wide t*threshold t j
  rw [mul_assoc];omega

theorem large (big : 4096*h₀ t < (S).card) :
    Real.sqrt (t.rows : ℝ) ≤ (S).card := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  exact_mod_cast (h₀_lower t).trans (Nat.pow_le_pow_left (show h₀ t ≤ (S).card by omega) 2)

end Glide
end NR15.Root.High
