import NR15.Height.Chain

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Height

open NR53 NR53.Wedge NR53.Wedge.Spin Module
variable {F I : Type} [Field F]
local notation "V" => I → F
local notation "D" => Ext F (I → F)
local notation "Op" => Ext F (I → F) ≃ₗ[F] Ext F (I → F)
variable {θ η : Option ℤ} {a b c l w u : ℤ} {i j k : I}
  {p q s : I → ℤ} {X Y : List I}
variable [DecidableEq I]
variable {x y z : Ext F (I → F)} {A : Form F (I → F)} {L : Set I} {v : I → F}
variable [Fintype I] {r : v j = 1}
open NR53.Skew
variable {α β : Structure I} {H : Form F (I → F)} {ρ π : I → ℤ}
  {B E : Ext F (I → F) ≃ₗ[F] Ext F (I → F)} {Z : List I}
variable {κ : Archive F I} {cut : ℕ → Option ℤ} {m n : ℕ}
variable {P : FamilyOut F I} {b₀ : Bool}
variable {K : Matrix I I F}
open Finset
variable {t k₁ k₂ : ℕ}
variable {S : Finset ℕ} {off : ℕ → ℤ}
variable {J : Type} {C : Finset J} {pieces : J → Finset ℕ} {times : J → ℕ → ℤ}

open scoped Classical

def cuts (C : Finset J) (pieces : J → Finset ℕ) (times : J → ℕ → ℤ) (q : J → ℤ)
    (t : ℕ) : Option ℤ :=
  if e : ∃ z ∈ C, t ∈ pieces z then some (q e.choose - times e.choose t) else none

def Limited (κ : Archive F I) (α : Structure I) (X : List I) (W : ℤ) :=
  ∀ cut, Chosen κ cut α X → ∑ t ∈ range κ.count, tally κ cut t ≤ W

variable {W : ℤ} {z₁ : J}

theorem inside (d : Set.PairwiseDisjoint (↑C) pieces)
    (q : J → ℤ) (h : z₁ ∈ C) (u : t ∈ pieces z₁) :
    cuts C pieces times q t = some (q z₁ - times z₁ t) := by
  have e : ∃ z ∈ C, t ∈ pieces z := ⟨z₁,h,u⟩
  have g : e.choose = z₁ := by
    by_contra f
    exact disjoint_left.mp (d e.choose_spec.1 h f) e.choose_spec.2 u
  rw [cuts,dite_eq_left e,g]

theorem limited_sum (w : Limited κ α X W) (a : Set.PairwiseDisjoint (↑C) pieces)
    (b : ∀ z ∈ C, Chain κ X (pieces z) (times z)) (f : J → ℤ) :
    ∑ z ∈ C, (hits κ (pieces z) (times z) (f z) - 4) ≤ W := by
  let c := cuts C pieces times f
  have k : Chosen κ c α X := by
    intro t _ _ n
    by_cases e : ∃ z ∈ C, t ∈ pieces z
    · exact (b _ e.choose_spec.1).seen t e.choose_spec.2
    · exact (n (dite_eq_right e)).elim
  refine le_trans (b:=∑ z ∈ C, ∑ t ∈ pieces z, tally κ c t)
    (sum_le_sum (fun z g => (b _ g).lower (fun _ u => inside a f g u))) ?_
  rw [← sum_biUnion a]
  refine le_trans (le_of_eq (sum_subset ?_ ?_)) (w _ k)
  · intro t h
    obtain ⟨z,g,u⟩ := mem_biUnion.mp h
    exact mem_range.mpr ((b _ g).valid t u)
  · intro t _ h
    exact idle _ (dite_eq_right (fun e => h (mem_biUnion.mpr e)))


end NR15.Height
