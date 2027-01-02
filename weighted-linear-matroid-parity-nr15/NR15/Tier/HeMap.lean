import NR15.Tier.HdInterval
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Reel
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Filtered NR15.Log NR15.Radius
open Branched Branched.Refill
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n m k l b t r a : ℕ} [NeZero n] [NeZero m]
  {i j : Fin n} {e : Fin m ↪ Fin n} {u v : Fin m} {w : Fin m → F} {x : Fin n → F}
  {A B : Matrix (Fin n) (Fin n) F} {X Y : Matrix (Fin m) (Fin m) F}
  {z g : Log.Book F} {entry : Log.Entry F} {f : Mem ℕ} {U V : Set (Fin n)}
  {κ κ' : Replace.Packet F} {κ₀ : Replace.Packet F} {μ : Fin n → Prop} {ν : Fin m → Prop}
  {α : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ} {r₀ : Bool}
  {T : FamilyOut F (Fin n)} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}


structure Mapped (e : Fin m ↪ Fin n) (κ : Replace.Packet F) (b : ℕ)
    (κ₀ : Replace.Packet F) : Prop where
  pivot : ∀ k < κ₀.1, Old.pin n κ (b+k) = e (Old.pin m κ₀ k)
  active : ∀ k < κ₀.1, Old.area n κ (b+k) = e '' Old.area m κ₀ k
  col : ∀ k < κ₀.1, ∀ i, (orderTag n κ).col (b+k) (e i) = (orderTag m κ₀).col k i
  within : ∀ k < κ₀.1, ∀ j, (orderTag n κ).col (b+k) j ≠ 0 → j ∈ Set.range e

namespace Mapped
variable (d : Mapped e κ b κ₀)
include d

theorem shear (h : k < κ₀.1) :
    inflate e (step m κ₀ k) = step n κ (b+k) := by
  rw [step,step,Old.delta,Old.delta,d.pivot _ h]
  apply inflate_change
  · intro j
    rw [offset,offset,d.col _ h]
    simp [Skew.axis,Pi.single_apply,e.injective.eq_iff]
  intro j v
  by_contra s
  have u : j ≠ e (Old.pin m κ₀ k) := fun g => s ⟨_,g.symm⟩
  have t : (orderTag n κ).col (b+k) j = 0 :=
    Classical.byContradiction fun z => s (d.within k h j z)
  exact v (by simp [offset,Skew.axis,t,Pi.single_apply,u,Ne.symm u])

theorem marked_iff (h : k < κ₀.1) :
    flagged κ₀ (μ ∘ e) k ↔ flagged κ μ (b+k) := by
  rw [flagged,flagged,d.active k h]
  constructor
  · rintro ⟨i,t,z⟩;exact ⟨e i,⟨_,t,rfl⟩,z⟩
  rintro ⟨i,⟨i,t,rfl⟩,z⟩;exact ⟨_,t,z⟩

theorem marks :
    inflate e (chain (step m κ₀) (flagged κ₀ (μ ∘ e)) κ₀.1) =
      marked κ μ b κ₀.1 :=
  inflate_chain _ _ _ _ (fun _ h => d.marked_iff h) (fun _ h _ => d.shear h)

theorem all :
    inflate e (chain (step m κ₀) (fun _ => True) κ₀.1) =
      full n κ b κ₀.1 :=
  inflate_chain _ _ _ _ (fun _ _ => Iff.rfl) (fun _ h _ => d.shear h)

end Mapped
end NR15.Reel
