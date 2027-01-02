import NR15.Tier.UjMount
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

namespace Charted
variable (a : Charted n κ χ z)
include a

theorem higher (u : k < o) (e : o < κ.1) (x : i ∈ Old.area n κ k) (w : i ∈ Old.area n κ o) :
    aboveSlot κ i o < aboveSlot κ i k := by
  have b := a.above_eq e w
  have c := a.above_eq (u.trans e) x
  have d := strict u x
  omega

theorem axis_higher (u : k < o) (e : o < κ.1)
    (x : i ∈ Old.area n κ k) (w : j ∈ Old.area n κ o)
    (t : Old.pin n κ k = Old.pin n κ o) :
    aboveSlot κ j o < aboveSlot κ i k := by
  have m := a.tape.pivot _ (u.trans e)
  rw [t] at m
  rw [a.same_count e w (a.tape.pivot _ e),a.same_count (u.trans e) x m]
  exact a.higher u e m (a.tape.pivot _ e)

theorem identical (u : k < κ.1) (v : o < κ.1)
    (x : i ∈ Old.area n κ k) (w : j ∈ Old.area n κ o)
    (p : Watch.Aligned z i j (mountSlot κ i k) (mountSlot κ j o)) : k = o := by
  have b := p.agree 0 (by simpa using p.valid)
  rw [add_zero,add_zero,a.tip u x,a.tip v w] at b
  have d := a.above_eq u x
  have f := a.above_eq v w
  have t := p.delta
  rcases lt_trichotomy k o with l|l|l
  · have := a.axis_higher l v x w (Fin.ext b);omega
  · exact l
  have := a.axis_higher l u w x (Fin.ext b.symm);omega

theorem event (x : 0 < k) (y : k ≤ depthOf z i) :
    ∃ o < κ.1, i ∈ Old.area n κ o ∧ k = mountSlot κ i o := by
  unfold depthOf at y
  rw [(a.slots i).size] at y
  obtain ⟨o,m,h,t⟩ := Glass.Slots.find (κ:=κ) (k:=i.val) (j:=κ.1)
    (show k-1 < Glass.depth κ i.val κ.1 by omega)
  exact ⟨_,m,h,by unfold mountSlot;omega⟩

theorem marked (u : k < κ.1) (x : i ∈ Old.area n κ k) (e : 0 < l)
    (p : Watch.Aligned z i j (mountSlot κ i k) l) :
    j ∈ Old.area n κ k ∧ l = mountSlot κ j k := by
  obtain ⟨o,b,h,t⟩ := a.event (i:=j) e (by have := p.delta;have := p.valid;omega)
  subst l
  have d := a.identical u b x h p
  subst o
  exact ⟨h,rfl⟩

theorem tall_at (u : k < κ.1) (x : i ∈ Old.area n κ k) :
    Glass.heightAt (piles n z i) (mountSlot κ i k) = (κ.2.1.2 k).2.2.2.1.toNat :=
  (a.slots i).length k u x

theorem delta_at (u : k < κ.1) (x : i ∈ Old.area n κ k) :
    ((piles n z i).2.2 (mountSlot κ i k - 1)).2.2.1 = Old.delta n κ k i := by
  rw [mountSlot,Nat.add_sub_cancel,(a.slots i).delta k u x,a.tape.addr _ u]
  have t : (orderTag n κ).col k i = κ.2.2 k i.val := by
    change rectangle κ.1 n κ.2.2 k i.val = _
    rw [rectangle,tab_in _ _ u,tab_in _ _ i.isLt]
  simp only [Old.delta,Wedge.offset,t,decide_eq_true_eq,Fin.val_inj,axis]
  by_cases g : i = Old.pin n κ k <;> simp [g,eq_comm]

end Charted
end NR53.Repair.Actual.Middle.Veil
