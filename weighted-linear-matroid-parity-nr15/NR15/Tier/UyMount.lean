import NR15.Pine.Adopt
import NR15.Tier.UxMount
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

def Earlier (n : ℕ) (κ : Replace.Packet F) (ν : Fin n → Prop) : Prop :=
  ∀ k < κ.1, Pine.Calm ν (Old.area n κ k) → Pine.Earlier n κ (Old.area n κ k) κ.1

theorem scored (t : Upper.Kept (orderTag n κ).Known true 0 γ root π p (signs χ) P A₀)
    (l : κ.1 = γ.nodes) (e : Ripe γ) (r : Weave.Rated n κ γ.zone π) (z : Earlier n κ ν) :
    Pine.Condition n (Cedar.replica n π κ) ν := by
  let a := Cedar.replica n π κ
  have m : ∀ i ∈ γ.zone, a.table.2 i.val = π i := fun _ _ => dite_eq_left (Fin.isLt _)
  have b := NR15.Root.Labels.supplied (x:=a) t l m (r _ rfl m) {i | ν i}
  have d := Needles.straight t e l
  have y (k) (u : k < κ.1) : ∃ i ∈ Old.area n κ k, (κ.2.1.2 k).1 = i.val :=
    ⟨_,d.1.pivot _ u,d.1.addr _ u⟩
  refine ⟨⟨d.2,y⟩,⟨?_,y⟩,z,fun k h u => b.2.2 k ⟨h,u⟩⟩
  intro k o h c i u w
  exact (t.taped.span.nested k o (Nat.zero_le _) h (by rwa [zero_add,← l])).resolve_right
    (fun v => v i u w)

theorem clipped_proper (a : Charted n κ χ z) (v : Fallen n z T y δ)
    (s : Clipped n y μ X) (p : Pine.Condition n (Cedar.replica n π κ) ν)
    (u : Extracted y μ X root J M α P A₀)
    (m : (Repair.printed y).1.1 = n) (l : ∀ i ∈ X, π i = x.2 i.val) :
    Pine.Proper n x (bundle y μ) ν := by
  have d : Canopy.Sorted n (bundle y μ) := Canopy.collected (z:=mask y μ) m
  refine Pine.proper (p.adopt (v.preserved a s ν) d (Cedar.legal u.kept u.count) ?_)
  intro k h i g
  change (Cedar.replica n π κ).table.2 i.val = x.2 i.val
  exact (dite_eq_left i.isLt).trans (l i (s.active h g))

theorem Extracted.verified (u : Extracted z μ X root J M α P A₀)
    (l : ∀ i ∈ X, leafPrice n z i = x.2 i.val) (c : readColors n x = shade n z) :
    Pine.Verified n x (bundle z μ) := by
  have b : shades n x = Branched.signs (shade n z) := congrArg _ c
  exact ⟨_,_,_,_,_,u.count,u.kept.adjust (π':=leafValues n x) (q:=evalAt n z.1.1.1.2)
    (t:=shades n x) (Branched.sign_odd _) (fun i h => ⟨l _ (u.zone ▸ h),rfl,congrFun b.symm i⟩)⟩

end NR53.Repair.Actual.Middle.Veil
