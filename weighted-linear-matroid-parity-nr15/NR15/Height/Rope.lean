import NR15.Height.Range
import NR15.Height.Nested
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
variable {g : ℕ → ℕ} {d : ℕ}

/-- Consecutive nodes of a chain in postorder, with cumulative lengths. -/
structure Rope (κ : Archive F I) (g : ℕ → ℕ) (d : ℕ) (off : ℕ → ℤ) : Prop where
  ok : ∀ t < d, g t < κ.count
  adj : ∀ t, t+1 < d → Edge κ (g t) (g (t+1))
  wait : ∀ t, t+1 < d → off (g (t+1)) = off (g t) + lengthAt κ (g t)

def slots (g : ℕ → ℕ) (d : ℕ) := (range d).image g

theorem Rope.strict (z : Rope κ g d off) (e : m < n) (v : n < d) : g m < g n := by
  induction n, e using Nat.le_induction with
  | base =>
    obtain ⟨_,_,a,_⟩ := z.adj m v
    exact a
  | succ n _ h =>
    obtain ⟨_,_,a,_⟩ := z.adj n v
    exact (h (by omega)).trans a

theorem Rope.inj (z : Rope κ g d off) : Set.InjOn g (↑(range d)) := by
  intro m f n k h
  rcases lt_trichotomy m n with a|a|a
  · exact ((z.strict a (mem_range.mp k)).ne h).elim
  · exact a
  · exact ((z.strict a (mem_range.mp f)).ne h.symm).elim

theorem Rope.chain (z : Rope κ g d off) (a : ∀ t < d, ∃ i ∈ X, κ.zone (g t) i) :
    Chain κ X (slots g d) off := by
  constructor
  · rintro j w
    obtain ⟨t,h,rfl⟩ := mem_image.mp w
    exact z.ok t (mem_range.mp h)
  · rintro j w
    obtain ⟨t,h,rfl⟩ := mem_image.mp w
    exact a t (mem_range.mp h)
  · refine ⟨g (d-1),?_⟩
    intro j w y
    obtain ⟨t,h,rfl⟩ := mem_image.mp w
    have r := mem_range.mp h
    have u : t+1 < d := by by_contra! e; exact y (congrArg g (by omega))
    exact ⟨_,mem_image_of_mem _ (mem_range.mpr u),z.adj t u,z.wait t u⟩


end NR15.Height
