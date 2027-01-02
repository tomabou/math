import NR15.Tier.LaDay
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Lobby
open NR53 Finset Skew Skew.Hubs Wedge Phys Front
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle Veil Veil.Release
open NR53.Branched NR53.Branched.Refill NR53.Branched.Restart
open NR53.Wedge.Spin NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested
open Phys.Reader
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {r p n h k : ℕ} {A : Mat F r p}
    {w : Fin p → ℤ} {J K : Selection p} {S S₀ T : Selection r}
    {L : Prices r h} {a : Layout p S n} {e : Reprice.Task (Ordinary.Name p S₀) n}
    {s : S ⊆ S₀} {c d : Upper (Fin n)} {α β : Spin.Structure (Fin n)}
    {f ρ φ : Fin n → Fin n} {π q τ σ η : Fin n → ℤ}
    {Q : FamilyOut F (Fin n)}
    {E A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
    {δ l l' : ℤ} {j i : Fin n} {P : Set (Fin n)}

open NR53.Branched.Rescan.Period NR53.Branched.Rescan.Period.Bound
open NR53.Wedge.Recover NR53.Wedge.Spin.Deferred.Ledger
variable [NeZero n] {U H : Type} [Fintype U] [Fintype H] {D : Family F (Fin n) U} {R : Hubs D H}
    {Y : H → FamilyOut F (Fin n)} {x y : Cabinet F} {v : Grid F}
    {B K₀ : Matrix (Fin n) (Fin n) F}
    {M₀ : (Fin n → F) →ₗ[F] (Fin n → F)}
    {G : Wedge.Form F (Fin n → F)} {m : Menu n}


variable {κ : Replace.Packet F} {M₁ : ℕ} 
    {Y' : Grid F} {X : Depot F} {b : Mem ℕ} {g : Mem Bool}
    {K₁ : Matrix (Fin n) (Fin n) F} {M₁' : (Fin n → F) →ₗ[F] (Fin n → F)}

open NR53.Front.Look
variable {rows : ℕ}


open NR53.Wedge.Spin.Deferred.Mixed
variable {μ : Fin n → Fin n} {V₀ : Grid F} {names : Mem ℕ} {virtual : Mem Bool}
    {P₀ P₁ P₂ : FamilyOut F (Fin n)}
    {A₁ A₂ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
    {ζ : Upper (Fin n)} {N : Wedge.Form F (Fin n → F)}

open NR15.Root.Weave NR53.Wedge.Spin.Fold

open NR15.Root NR15.Root.Needles NR53.Postorder.Split


open NR15.Watch NR53.Branched.Reduce.Peel NR53.Repair.Actual.Middle.Veil.Prefixes
variable {ν : Fin n → Prop} {χ : Fin n → Bool}
    {M N₀ H₀ t₀ b₀ : ℕ} {D₀ : Postorder.Split.Table}


open Nested.Cut
variable {lit : Mem Bool} {a₀ W : ℕ} {w₀ : Set (Fin n) → Prop}
open Pinnacle.Express Pinnacle.Express.Arc
variable {rel : Fin n → Fin n → Prop} {Δ : Set (Fin n)} {gate : Set (Fin n) → Prop}

open NR15.Tier.Track Postorder Branched.Restitch NR15.Root.Mid
open Postorder.Split Postorder.Split.Pages Postorder.Split.Pages.Compressed
open Branched.UpperFile Contacts.Remap
variable {κ₁ : Replace.Packet F} {T₀ T₁ : ℕ}

namespace Docket
variable (t : Docket a c f μ π (signs (rowBits n rows)) rows y V₀ names virtual B
      d Q A₁ G ζ P₁ E q P₂ A₂ N)
include t


theorem mix_outside
    (h : Approved (menu a c π (leafPrice n y) (signs (rowBits n rows))) f μ
      (leafPrice n y) (signs (rowBits n rows)) c.zone)
    (s : Observed.Source n rows y) (u : i ∉ c.zone) :
    ((Observed.stack n y).2.1 i.val).2 = (1,0) := by
  obtain ⟨_,_,g,_⟩ := t.transcript
  have g₀ := g.kept
  rw [color_of s.size] at g₀
  have v := h.of_matches g.leaves g.zone.subset
  obtain ⟨xs,k,_,p,Y,Q,v₀,ac,_⟩ := Mixed.forest g₀ (Retie.sign_odd _)
  have left := v.along ac
  have path := Reduce.stack p (g.count.trans k.symm)
  have partner := v₀.partners left.large left.swaps
  have fit : Reduce.Peel.Gathers μ (Fold.fold xs) (leafPrice n y)
      (NR53.Repair.Actual.Gauge.trim n (logbook y) (padAxes (leafPrice n y) 0)) :=
    Reduce.Peel.gather path partner (fun j => pad_axis _ _ j)
  rw [observed_eq,(fit.2.1 i).1]
  exact (Mixed.untouched (fun z t => v₀.under z (List.mem_filter.mp t).1) partner
    (show i ∉ Y.zone by rw [ac.zone,g.zone];exact u)).1

end Docket
end NR15.Flag.Lobby

