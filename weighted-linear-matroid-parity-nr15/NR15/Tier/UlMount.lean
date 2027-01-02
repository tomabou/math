import NR15.Tier.UkMount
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

namespace Charted

theorem nameAt (h : d ≤ depthOf z i) :
    pointed z i.val (depthOf z i - d) = Level.label z i.val d := by
  unfold depthOf piles at *
  unfold pointed savedName Level.label Level.depth
  split_ifs <;> first | rfl | omega

theorem duration (h : d ≤ depthOf z i) :
    Glass.heightAt (piles n z i) (depthOf z i - d) = lengthAt (z.2 i.val) d := by
  unfold depthOf piles at *
  unfold Glass.heightAt lengthAt
  split_ifs <;> first | rfl | omega

variable (a : Charted n κ χ z)
include a

theorem above_lt (u : k < κ.1) (x : i ∈ Old.area n κ k) :
    aboveSlot κ i k < depthOf z i := by
  rw [a.above_eq u x]
  exact Nat.lt_add_of_pos_right (Nat.succ_pos _)

theorem level_at (u : k < κ.1) (x : i ∈ Old.area n κ k) :
    Level.label z i.val (aboveSlot κ i k) = (Old.pin n κ k).val := by
  rw [← nameAt (a.above_lt u x).le,a.above_eq u x,Nat.add_sub_cancel_left]
  exact a.tip u x

theorem duration_at (u : k < κ.1) (x : i ∈ Old.area n κ k) :
    lengthAt (z.2 i.val) (aboveSlot κ i k) = (κ.2.1.2 k).2.2.2.1.toNat := by
  rw [← duration (a.above_lt u x).le,a.above_eq u x,Nat.add_sub_cancel_left]
  exact a.tall_at u x

theorem reverse_event (h : d < depthOf z i) :
    ∃ o < κ.1, i ∈ Old.area n κ o ∧ d = aboveSlot κ i o := by
  obtain ⟨o,v,w,t⟩ := a.event (Nat.sub_pos_of_lt h) (Nat.sub_le _ _)
  exact ⟨o,v,w,by have := a.above_eq v w;omega⟩

theorem coincide (u : k < κ.1) (x : i ∈ Old.area n κ k)
    (w : aboveSlot κ i k < depthOf z j)
    (e : Level.label z j.val (aboveSlot κ i k) = (Old.pin n κ k).val) :
    j ∈ Old.area n κ k := by
  obtain ⟨o,v,y,t⟩ := a.reverse_event w
  rw [t,a.level_at v y] at e
  rcases lt_trichotomy k o with l|l|l
  · have := a.axis_higher l v x y (Fin.ext e.symm);omega
  · exact l.symm ▸ y
  have := a.axis_higher l u y x (Fin.ext e);omega

theorem ancestor (u : k < κ.1) (x : i ∈ Old.area n κ k) (w : j ∈ Old.area n κ k)
    (h : d ≤ aboveSlot κ i k) :
    Level.label z i.val d = Level.label z j.val d ∧ lengthAt (z.2 i.val) d = lengthAt (z.2 j.val) d := by
  obtain ⟨o,v,y,t⟩ := a.reverse_event (h.trans_lt (a.above_lt u x))
  have l : k ≤ o := le_of_not_gt fun l => by have := a.higher l u y x;omega
  have b := (a.upper x w l v).mp y
  have r := (a.same_count v y b)
  rw [t,a.level_at v y,a.duration_at v y,r,a.level_at v b,a.duration_at v b]
  exact ⟨rfl,rfl⟩

theorem paths (u : k < κ.1) (x : i ∈ Old.area n κ k) (w : j ∈ Old.area n κ k)
    (h : d ≤ aboveSlot κ i k + 1) :
    pathLength (z.2 i.val) d = pathLength (z.2 j.val) d := by
  apply Finset.sum_congr rfl
  intro t ht
  exact (a.ancestor u x w (by rw [Finset.mem_range] at ht;omega)).2

end Charted
end NR53.Repair.Actual.Middle.Veil
