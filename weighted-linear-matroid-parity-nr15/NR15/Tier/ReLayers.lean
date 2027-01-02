import NR15.Tier.RcHeaders
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Spur
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l b t r a d o i₀ j₀ q c u v : ℕ} [NeZero n]
  {i j : Fin n} {x : Fin n → F} {A B K W G : Matrix (Fin n) (Fin n) F}
  {κ : Replace.Packet F} {μ : Fin n → Prop}
  {α : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ} {r₀ : Bool}
  {T : FamilyOut F (Fin n)} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {N H Q : ℕ} {m : Mem Bool} {Z : List (Fin n)}
  {ι : Type*} {S : ι → ℝ} {δ : ℝ}

local notation "Γ" => orderTag n κ
local notation "zone" => Old.area n κ
local notation "tip" => Old.pin n κ

variable {y : Schedule}


def Member (κ : Replace.Packet F) (μ : Fin n → Prop) (y : Schedule) (q t k : ℕ) :=
  (Reel.flagged κ μ k ∧ level n κ k = q) ∧ y.2 k = t

def Active (κ : Replace.Packet F) (μ : Fin n → Prop) (y : Schedule) (q t : ℕ) :=
  Member κ μ y q t t

def pieces (κ : Replace.Packet F) (μ : Fin n → Prop) (y : Schedule) (q t : ℕ) :=
  (range κ.1).filter (Member κ μ y q t)

theorem mem_piece : k ∈ pieces κ μ y q t ↔ k < κ.1 ∧ Member κ μ y q t k := by
  simp [pieces]

namespace Engine
variable (h : Engine n d N H Q κ μ m) (z : Labels n κ μ y)
include h

theorem nested (a₀ : k ≤ l) (b₀ : l < κ.1) (u₀ : i ∈ Old.area n κ k)
    (w₀ : i ∈ Old.area n κ l) : Old.area n κ k ⊆ Old.area n κ l := by
  rcases a₀.eq_or_lt with rfl|u
  · exact subset_rfl
  exact (h.ordered.monotone k l u b₀).resolve_right
    fun r => Set.disjoint_left.mp r w₀ u₀

include z

theorem owner (w : k ≤ l) (e : l < κ.1) (g : level n κ k = level n κ l)
    (s : Old.area n κ k ⊆ Old.area n κ l) : y.2 k = y.2 l := by
  have a := w.trans_lt e
  have q := z.max k l w e g s
  have t := (h.proper a).pivot
  exact le_antisymm (z.max _ _ q (z.lt _ a) (g.symm.trans (z.same _ a))
      (h.nested q (z.lt _ a) (s t) (z.includeZone _ a t)))
    (z.max _ _ (w.trans (z.le _ e)) (z.lt _ e) (g.trans (z.same _ e))
      (s.trans (z.includeZone _ e)))

theorem active (a₀ : k < κ.1) (p : Member κ μ y q t k) :
    t < κ.1 ∧ Active κ μ y q t := by
  rcases p with ⟨⟨⟨i,a,v⟩,w⟩,rfl⟩
  have r := h.owner z (z.le _ a₀) (z.lt _ a₀) (z.same _ a₀) (z.includeZone _ a₀)
  exact ⟨z.lt _ a₀,⟨⟨i,z.includeZone _ a₀ a,v⟩,(z.same _ a₀).symm.trans w⟩,r.symm⟩

theorem comparable (a₀ : k < l) (b₀ : l < κ.1)
    (p : Member κ μ y q t k) (p' : Member κ μ y q t l) :
    Old.area n κ k ⊆ Old.area n κ l := by
  have r : y.2 k = y.2 l := p.2.trans p'.2.symm
  have u₁ := z.includeZone k (a₀.trans b₀)
  have v₁ := z.same k (a₀.trans b₀)
  rw [r] at u₁ v₁
  exact h.band_meets a₀ b₀ u₁ (z.includeZone _ b₀) v₁ (z.same _ b₀)

theorem interior (a₀ : k ≤ u) (v₁ : u ≤ l) (b₀ : l < κ.1)
    (p : Member κ μ y q t k) (p' : Member κ μ y q t l)
    (x₁ : i ∈ Old.area n κ k) (x₂ : i ∈ Old.area n κ u) :
    Member κ μ y q t u := by
  have f := h.nested a₀ (v₁.trans_lt b₀) x₁ x₂
  have g : i ∈ Old.area n κ l := by
    rcases (a₀.trans v₁).eq_or_lt with rfl|w
    · exact x₁
    exact h.comparable z w b₀ p p' x₁
  have e := h.nested v₁ b₀ x₂ g
  have q₁ := le_antisymm (level_mono f)
    ((level_mono e).trans_eq (p'.1.2.trans p.1.2.symm))
  obtain ⟨j,r,w⟩ := p.1.1
  exact ⟨⟨⟨j,f r,w⟩,q₁.symm.trans p.1.2⟩,
    (h.owner z a₀ (v₁.trans_lt b₀) q₁ f).symm.trans p.2⟩

theorem apart (e : k < κ.1) (v₁ : l < κ.1) (p : Active κ μ y q k)
    (p' : Active κ μ y q l) (ne : k ≠ l) :
    Disjoint (Old.area n κ k) (Old.area n κ l) := by
  apply Set.disjoint_left.mpr
  intro i a₀ b₀
  have r : y.2 k = y.2 l := by
    rcases le_total k l with c|c
    · exact h.owner z c v₁ (p.1.2.trans p'.1.2.symm) (h.nested c v₁ a₀ b₀)
    exact (h.owner z c e (p'.1.2.trans p.1.2.symm) (h.nested c e b₀ a₀)).symm
  exact ne (p.2.symm.trans (r.trans p'.2))

end Engine
end NR15.Spur

