import NR15.Tier.VtMount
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

open Actual.Gauge Spin.Deferred.Nested
variable {ρ ψ : Fin n → Fin n} {R₀ : Reduce.Peel.State F} {fees : Mem ℤ} {m : Menu n}
  {J K G : Matrix (Fin n) (Fin n) F} {A : (Fin n → F) →ₗ[F] (Fin n → F)}

open NR15.Filtered NR15.Cedar Branched.Rescan
variable {x : Tableau F}

variable {Q P₂ : FamilyOut F (Fin n)} {ζ : Upper (Fin n)}
 {A₁ A₂ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
 {K₀ K₁ : Form F (Fin n → F)} {names : Mem ℕ} {virtual : Mem Bool} {V : Grid F} {M : ℕ}



open NR15.Pine
variable {root : Fin n → Fin n}

def EarlierBelow (n : ℕ) (κ : Replace.Packet F) (ν : Fin n → Prop) (s : ℕ) :=
  ∀ k < κ.1, Pine.Calm ν (Old.area n κ k) →
    ∀ i ∈ Old.area n κ k, s ≤ aboveSlot κ i k →
      Pine.Earlier n κ (Old.area n κ k) κ.1

structure LocalOrder (n : ℕ) (κ : Replace.Packet F) (π : Fin n → ℤ) (ν : Fin n → Prop) (s : ℕ) : Prop where
  valid : Cedar.Legal n κ
  form : Pine.Shape n κ
  order : EarlierBelow n κ ν s
  rule : ∀ k < κ.1, Pine.Calm ν (Old.area n κ k) →
    Cedar.Wins (replica n π κ) n k ∧ Cedar.Narrow (replica n π κ) n k

theorem ordered_below {s : ℕ} (t : Upper.Kept (orderTag n κ).Known true 0 γ root π p (signs χ) P A₀)
    (l : κ.1 = γ.nodes) (e : Ripe γ) (r : Weave.Rated n κ γ.zone π) (z : EarlierBelow n κ ν s) :
    LocalOrder n κ π ν s := by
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


end Prefixes
end NR53.Repair.Actual.Middle.Veil
