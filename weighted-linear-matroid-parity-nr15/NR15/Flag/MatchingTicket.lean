import NR15.Root.MdGuideLow
import NR15.Flag.MatchingRows
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle.Veil
open Matrix Finset Skew Skew.Hubs Front Phys Wedge Wedge.Spin
open Phys.Reader Phys.Reader.Collect Spin.Deferred Branched Branched.Rescan.Period
open NR15 NR15.Root NR15.Watch NR15.Flag
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n : ℕ} [NeZero n]
  {κ κ' : Replace.Packet F} {i j t : Fin n} {b e k o l r d : ℕ}
  {z y : Cabinet F} {χ : Fin n → Bool} {p q π : Fin n → ℤ}
  {α : Spin.Structure (Fin n)} {γ : Upper (Fin n)}
  {P : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {f : Fin n → Fin n} {X : Set (Fin n)} {μ : Mem Bool}

namespace Prefixes
open Branched.Reduce Branched.Reduce.Peel NR53.Repair.Actual.Middle.Veil.Release
variable {χ₁ : Fin n → Bool} {T : ℕ} {ν : Fin n → Prop} {d₀ : Fin n → ℕ}

open Spin.Fold
variable {xs ys ws : List (Slip F (Fin n))} {a₀ b₀ : Slip F (Fin n)} {η : Replace.Packet F}


namespace Matching

open NR15.Height NR15.Tier.Track NR15.Root.Tidy
variable {c : ℕ → Option ℤ} {W : ℕ}
local notation "A₁" => orderTag n κ
local notation "A₂" => orderTag n η

namespace Rows
variable (u : Rows n κ η)
include u

theorem edge (h : k < κ.1) (v : Edge (A₂) (u.f k) l) :
    Edge (A₁) k (u.g l) := by
  obtain ⟨i,a,b,d,e,f⟩ := v
  have d' : l < η.1 := d
  have m := u.enter k h
  have r := u.exit l d'
  have p : i ∈ Old.area n κ k := by rw [m.zone];exact a
  have q : i ∈ Old.area n κ (u.g l) := by rw [r.zone];exact e
  refine ⟨i,p,(earlier m r p q).mpr b,r.old,q,?_⟩
  intro s low high w
  have y := u.enter s (high.trans r.old)
  apply f (u.f s) ((earlier m y p w).mp low) ((earlier y r w q).mp high)
  exact (Set.ext_iff.mp y.zone _).mp w

theorem ticket (t : ∀ k < κ.1, lengthAt (A₁) k = lengthAt (A₂) (u.f k))
    (j : ∀ k < κ.1, beginAt (A₁) k = beginAt (A₂) (u.f k))
    (p : Tidy.Invoice n κ ν W) :
    Tidy.Invoice n η ν W := by
  obtain ⟨Z,u₁,u₂⟩ := p.amount
  refine ⟨Z,u₁,fun cut w => ?_⟩
  let g := cut ∘ u.f
  have r : Touches (A₁) g {i | i ∈ Z} := by
    intro k h i
    obtain ⟨l,b,c⟩ := w _ (u.forward h) i
    exact ⟨l,b,(Set.ext_iff.mp (u.enter k h).zone _).mpr c⟩
  have a (k) (h : k < κ.1) : linked (A₂) cut (u.f k) → linked (A₁) g k := by
    rintro (y|⟨l,e,d⟩)
    · exact Or.inl y
    obtain ⟨_,_,_,b,_⟩ := id e
    refine Or.inr ⟨_,u.edge h e,?_⟩
    simp only [g,Function.comp_apply,t _ h,d,u.right _ b]
  refine le_trans ?_ (u₂ g r)
  have e := u.sums (v:=fun i => Height.tally (A₂) cut (u.f i))
    (w:=Height.tally (A₂) cut) (fun _ _ => rfl)
  rw [← e]
  apply sum_le_sum
  intro k h
  have b := mem_range.mp h
  simp only [Height.tally,← j _ b,← t _ b]
  change _ ≤ meet (cut (u.f k)) _ _ - _
  by_cases q : linked (A₂) cut (u.f k)
  · rw [ite_eq_left q,ite_eq_left (a k b q)]
  rw [ite_eq_right q]
  split <;> omega

end Rows
end Matching
end Prefixes
end NR53.Repair.Actual.Middle.Veil
