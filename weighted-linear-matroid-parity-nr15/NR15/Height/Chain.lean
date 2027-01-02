import NR15.Height.Tally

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

/-- A contiguous piece of a marked chain. The offset increases by
the branch length on passage to the next enclosing record. -/
structure Chain (κ : Archive F I) (X : List I) (S : Finset ℕ) (off : ℕ → ℤ) : Prop where
  valid : ∀ t ∈ S, t < κ.count
  seen : ∀ t ∈ S, ∃ i ∈ X, κ.zone t i
  line : ∃ b, ∀ t ∈ S, t ≠ b → ∃ u ∈ S, Edge κ t u ∧ off u = off t + lengthAt κ t

def call (κ : Archive F I) (off : ℕ → ℤ) (a : ℤ) (t : ℕ) :=
  meet (some (a-off t)) (beginAt κ t) (lengthAt κ t)

def hits (κ : Archive F I) (S : Finset ℕ) (off : ℕ → ℤ) (a : ℤ) :=
  ∑ t ∈ S, call κ off a t

theorem Chain.lower (d : Chain κ X S off)
    (e : ∀ t ∈ S, cut t = some (a-off t)) :
    hits κ S off a - 4 ≤ ∑ t ∈ S, tally κ cut t := by
  obtain ⟨b,g⟩ := d.line
  have w : ∑ t ∈ S, (if t = b then (4:ℤ) else 0) ≤ 4 := by
    rw [sum_ite_eq']; split <;> norm_num
  rw [hits,sub_le_iff_le_add]
  apply le_trans _ (add_le_add le_rfl w)
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro t h
  rw [tally,e t h,call]
  split
  · split <;> omega
  · rename_i r
    by_cases y : t = b
    · rw [ite_eq_left y]; omega
    obtain ⟨u,p,z,f⟩ := g t h y
    apply False.elim
    apply r
    right
    refine ⟨u,z,?_⟩
    rw [e t h,e u p,Height.lower,Option.map,f,sub_add_eq_sub_sub]

theorem idle (κ : Archive F I) (e : cut t = none) : tally κ cut t = 0 := by
  rw [tally,ite_eq_left (show linked κ cut t from .inl e),e,meet,sub_zero]


end NR15.Height
