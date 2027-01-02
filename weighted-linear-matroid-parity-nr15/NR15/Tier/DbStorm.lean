import NR15.Tier.DaStorm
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

structure Elapsed (c : Upper (Fin n)) (κ : Replace.Packet F) (π : Fin n → ℤ) (χ : Fin n → Bool)
    (skip : Set (Fin n) → Prop) (T₀ : ℕ) (y : Cabinet F) : Prop where
  tariff : ∀ i ∈ c.hidden, |leafPrice n y i - π i| +
    |(Repair.length (piles n y i):ℤ) - allowance κ i.val| ≤ (T₀:ℤ)
  bound : ∀ (w : Set (Fin n) → Bool → Prop), (∀ L j, skip L → ¬w L j) → ∀ (i : Fin n),
    amount n (logbook y) χ w i ≤ amount n κ χ w i + T₀
  valid : ∀ i, TrueDepth (piles n y i)


namespace Docket
variable (t : Docket a c f μ π (signs (rowBits n rows)) rows y V₀ names virtual B
      d Q A₁ G ζ P₁ E q P₂ A₂ N)
include t

set_option maxHeartbeats 1800000 in
theorem clocked (s : Observed.Source n rows y)
    (time : Elapsed c κ π (rowBits n rows) gate T₀ y)
    (pa : Partners a c μ)
    (pay : PayIn c f π (leafPrice n y)) (h₀ : Labels f ρ c)
    (even : c.FitsLeaves π (signs (rowBits n rows))) (z : c.Lasting ρ (signs (rowBits n rows)))
    (large : Mixed.Spacious c) (u : c.Separate) :
    Clocked c ζ κ (report n rows y).1 (rowBits n rows) gate T₀ := by
  obtain ⟨_,_,g,_⟩ := t.transcript
  have k := t.served.shaved
  have ap := approved pa pay h₀ even z large
  have b := charted_raw g s time.valid
  refine ⟨fun _ _ h => Match.from_site t.items (sites_back k.change h),
    k.tape.clean.build.separate,?_,fun w c i =>
      (t.duration_report w i).trans (time.bound w c i)⟩
  intro l α v i hi
  have r := Match.site t.items u t.zone v hi
  have q := (sites_eq k.change g.kept.clean.build.separate (Match.room t.items large)).mpr r
  refine ⟨_,q,?_⟩
  have m := time.tariff i (v.below hi)
  rw [slots_allowance (b.slots i),← change_abs pay (v.zone hi),← t.site_report ap s (v.below hi)] at m
  have a₁ := abs_le.mp (le_rfl : |leafPrice n y (f i) - π (f i)| ≤ |leafPrice n y (f i) - π (f i)|)
  have a₂ := abs_le.mp (le_rfl : |(allowance (report n rows y).1 i.val:ℤ) - allowance κ i.val| ≤ _)
  constructor <;> apply abs_le.mpr <;> omega
end Docket
end NR15.Flag.Lobby
