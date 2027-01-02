import NR15.Tier.AmStorm
import NR15.Flag.MatchingRetie
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle.Veil
open Matrix Finset Skew Skew.Hubs Front Phys Wedge Wedge.Spin
open Phys.Reader Phys.Reader.Collect Spin.Deferred Branched Branched.Rescan.Period
open NR15 NR15.Root NR15.Watch NR15.Flag
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n : ℕ} [NeZero n]
  {κ κ' : Replace.Packet F} {i j t : Fin n} {b k o l d : ℕ}
  {z y : Cabinet F} {χ : Fin n → Bool} {p q π : Fin n → ℤ}
  {α : Spin.Structure (Fin n)} {γ : Upper (Fin n)}
  {P : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {f : Fin n → Fin n} {X : Set (Fin n)} {μ : Mem Bool}

open Phys.Bands

variable {T : ℕ} {δ r₀ : Fin n → ℕ}

open Spin.Deferred.Nested
variable {J K : Matrix (Fin n) (Fin n) F} {M : (Fin n → F) →ₗ[F] (Fin n → F)}
  {root : Fin n → Fin n}

open Branched.Reduce Branched.Reduce.Peel Branched.Rescan NR53.Repair.Actual.Forest

open NR53.Repair.Actual.Middle.Veil.Release
variable {m : Menu n} {τ : Account n} {φ g : Fin n → Fin n}
  {X₀ H₀ L : Set (Fin n)} {Y : Set (Fin n)} {side : Fin n → Bool}

variable {ν : Fin n → Prop} {χ' : Fin n → Bool}

variable {x : Tableau F}

open NR15.Cedar
variable {P' : FamilyOut F (Fin n)} {B₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {π' : Fin n → ℤ} {I : Set ℕ}

open NR15.Radius NR53.Branched.Refill NR53.Branched.Rescan.Renew
open NR15.Small.Screen.Dual.Terminal NR15.Small.Screen.Dual.Forecast.Sprint
variable {h W r₁ p₁ : ℕ} {Λ : Selection r₁} {a₀ : Layout p₁ Λ n} {V : Grid F}
  {C D : Matrix (Fin n) (Fin n) F} {labels mates : Mem ℕ} {inc : Mem ℤ}
  {b₀ : Review.Data F}


open Prefixes
variable {w : Review.Data F} {solver : Sparse.Input F → Sparse.Stage F}
  {β : Spin.Structure (Fin n)} {G D₀ D₁ : Matrix (Fin n) (Fin n) F}
  {B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)} {O : Form F (Fin n → F)}
  {out : Raise.Done F} {file : Refill.File F} {z' : Cabinet F}

open NR15.Filtered
namespace Pinnacle

open Spin.Deferred.Nested.Cut
variable {N H R R' t₀ b₁ P₀ : ℕ} {η : Replace.Packet F} {G₀ : Fin n → FamilyOut F (Fin n)}
    {pin : Fin n → Fin n}


open NR15.Root.Mid Branched.Restart Period.Bound
variable {x₁ : Pencil F} {y₁ : Atlas F} {S₀ S : Selection r₁} {s : S ⊆ S₀}
    {task : Reprice.Task (Ordinary.Name p₁ S₀) n} {c ξ ζ : Upper (Fin n)}
    {Q P₁ P₂ : FamilyOut F (Fin n)}
    {E E₁ E₂ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
    {A O₁ : Wedge.Form F (Fin n → F)} {σ : Fin n → ℤ}
    {z₀ : Shelf F} {U V₀ W₀ : Grid F} {D' : Postorder.Split.Table} {p₀ : Mem ℕ}
    {a : Mem ℕ} {h₁ : Mem F} {u₁ : Addr} {symbols : Mem Bool}

open Lobby Glass
variable {j₁ : Fin n → Fin n}

open Intake
variable {buf : Buffer F} {M' : (Fin n → F) →ₗ[F] (Fin n → F)}

variable {p₂ : ℕ} {a₁ : Layout p₂ (∅ : Selection 0) n} {U₂ : Grid F}
    {q₁ : Fin n → ℤ}


namespace Express
universe ug
variable {ex : NR15.Exception.Solver.{ug} F} {Q₁ Q₂ : ℕ}

open NR15.Height NR15.Tier.Track NR15.Root.Tidy
variable {ι₀ : ℕ → ℕ}


namespace SliceOf
variable (hSlice : SliceOf n κ η ι₀)
include hSlice
local notation "A₁" => orderTag n κ
local notation "A₂" => orderTag n η

theorem ticket (t : ∀ k < η.1, Height.lengthAt (A₁) (ι₀ k) = Height.lengthAt (A₂) k)
    (j : ∀ k < η.1, beginAt (A₁) (ι₀ k) = beginAt (A₂) k)
    (p : Tidy.Invoice n κ ν W) : Tidy.Invoice n η ν W := by
  obtain ⟨Z,u₁,u₂⟩ := p.amount
  refine ⟨Z,u₁,fun cut w => ?_⟩
  let im := (range η.1).image ι₀
  have inside : im ⊆ range κ.1 := by
    intro k h
    obtain ⟨o,b,rfl⟩ := mem_image.mp h
    exact mem_range.mpr (hSlice.slot _ (mem_range.mp b)).old
  have pre : ∀ k ∈ im, ∃ l ∈ range η.1, ι₀ l = k := fun _ => mem_image.mp
  let g := fun k => if h : k ∈ im then cut (pre k h).choose else none
  have eg (k) (h : k < η.1) : g (ι₀ k) = cut k := by
    have b : ι₀ k ∈ im := mem_image_of_mem _ (mem_range.mpr h)
    unfold g
    rw [dite_eq_left b]
    exact congrArg cut (hSlice.inj (pre _ b).choose_spec.1 (mem_range.mpr h) (pre _ b).choose_spec.2)
  have r : Touches (A₁) g {i | i ∈ Z} := by
    intro k _ h
    by_cases m : k ∈ im
    · obtain ⟨o,b,rfl⟩ := pre k m
      rw [eg _ (mem_range.mp b)] at h
      obtain ⟨l,d,c⟩ := w o (mem_range.mp b) h
      exact ⟨l,d,(Set.ext_iff.mp (hSlice.slot _ (mem_range.mp b)).zone _).mpr c⟩
    exact (h (dite_eq_right m)).elim
  have link (k) (h : k < η.1) : linked (A₂) cut k → linked (A₁) g (ι₀ k) := by
    rintro (y|⟨l,e,d⟩)
    · exact Or.inl ((eg _ h).trans y)
    obtain ⟨_,_,_,b,_⟩ := id e
    refine Or.inr ⟨_,hSlice.edge h e,?_⟩
    rwa [eg _ h,eg _ b,t k h]

  refine le_trans ?_ (u₂ g r)
  have sums : ∑ k ∈ im, Height.tally (A₁) g k = ∑ k ∈ range κ.1, Height.tally (A₁) g k :=
    sum_subset inside (fun k _ m => by
      have b : g k = none := dite_eq_right m
      rw [Height.tally,b,ite_eq_left (show linked (A₁) g k from .inl b)]
      rfl)
  rw [← sums,sum_image hSlice.inj]
  apply sum_le_sum
  intro k h
  have b := mem_range.mp h
  simp only [Height.tally,j _ b,t _ b,eg _ b]
  by_cases q : linked (A₂) cut k
  · rw [ite_eq_left q,ite_eq_left (link k b q)]
  rw [ite_eq_right q]
  split <;> omega

end SliceOf


end Express
end Pinnacle
end NR53.Repair.Actual.Middle.Veil
