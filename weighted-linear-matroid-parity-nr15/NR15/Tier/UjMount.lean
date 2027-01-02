import NR15.Tier.UiRoll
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

def mountSlot (κ : Replace.Packet F) (i : Fin n) (k : ℕ) := Glass.depth κ i.val k + 1
def aboveSlot (κ : Replace.Packet F) (i : Fin n) (k : ℕ) :=
  Glass.depth κ i.val κ.1 - mountSlot κ i k

structure Charted (n : ℕ) [NeZero n] (κ : Replace.Packet F) (χ : Fin n → Bool)
    (z : Cabinet F) : Prop where
  tape : Match.Straight n χ κ
  slots : ∀ i : Fin n, Glass.Slots κ i.val (piles n z i) (pinOf z i) (pointed z i.val 0)

namespace Charted
variable (a : Charted n κ χ z)

theorem bound (u : k < κ.1) (x : i ∈ Old.area n κ k) :
    mountSlot κ i k ≤ Glass.depth κ i.val κ.1 :=
  Glass.depth_lt x u

theorem strict (u : k < o) (x : i ∈ Old.area n κ k) : mountSlot κ i k < mountSlot κ i o :=
  Nat.succ_lt_succ (Glass.depth_lt x u)

include a

theorem fit (u : k < κ.1) (x : i ∈ Old.area n κ k) :
    mountSlot κ i k ≤ depthOf z i := (bound u x).trans_eq (a.slots i).size.symm

theorem tip (u : k < κ.1) (x : i ∈ Old.area n κ k) :
    pointed z i.val (mountSlot κ i k) = (Old.pin n κ k).val :=
  ((a.slots i).top k u x).trans (a.tape.addr _ u)

theorem above_eq (u : k < κ.1) (x : i ∈ Old.area n κ k) :
    depthOf z i = aboveSlot κ i k + mountSlot κ i k := by
  unfold depthOf aboveSlot
  rw [(a.slots i).size,Nat.sub_add_cancel (bound u x)]

theorem upper (x : i ∈ Old.area n κ k) (w : j ∈ Old.area n κ k)
    (u : k ≤ o) (v : o < κ.1) :
    i ∈ Old.area n κ o ↔ j ∈ Old.area n κ o := by
  rcases eq_or_lt_of_le u with rfl|y
  · exact iff_of_true x w
  rcases a.tape.ordered.monotone k o y v with p|p
  · exact iff_of_true (p x) (p w)
  exact iff_of_false (fun z => Set.disjoint_left.mp p z x)
    (fun z => Set.disjoint_left.mp p z w)

theorem ranks (x : i ∈ Old.area n κ k) (w : j ∈ Old.area n κ k)
    (u : k ≤ o) (v : o ≤ κ.1) :
    Glass.depth κ i.val o + mountSlot κ j k = Glass.depth κ j.val o + mountSlot κ i k := by
  induction o, u using Nat.le_induction with
  | base => unfold mountSlot;omega
  | succ l h ih =>
    have b : Glass.has κ i.val l = true ↔ Glass.has κ j.val l = true := a.upper x w h v
    rw [Glass.depth_succ,Glass.depth_succ]
    have := ih (by omega)
    by_cases q : Glass.has κ i.val l = true
    · rw [ite_eq_left q,ite_eq_left (b.mp q)];omega
    rw [ite_eq_right q,ite_eq_right (mt b.mpr q)];omega

theorem same_count (u : k < κ.1) (x : i ∈ Old.area n κ k) (w : j ∈ Old.area n κ k) :
    aboveSlot κ i k = aboveSlot κ j k := by
  have := a.ranks x w u.le le_rfl
  unfold aboveSlot
  omega

theorem align (u : k < κ.1) (x : i ∈ Old.area n κ k) (w : j ∈ Old.area n κ k) :
    Watch.Aligned z i j (mountSlot κ i k) (mountSlot κ j k) := by
  have d := a.ranks x w u.le le_rfl
  refine ⟨a.fit u x,?_,?_⟩
  · unfold depthOf
    rw [(a.slots i).size,(a.slots j).size,d]
  intro r e
  unfold depthOf at e
  rw [(a.slots i).size] at e
  obtain ⟨o,c,h,s⟩ := Glass.Slots.find (κ:=κ) (k:=i.val) (j:=κ.1)
    (show Glass.depth κ i.val k + r < Glass.depth κ i.val κ.1 by unfold mountSlot at e;omega)
  have v : k ≤ o := by
    by_contra! b
    have := Glass.depth_lt h b
    omega
  have y := (a.upper x w v c).mp h
  have t := a.ranks x w v c.le
  rw [show mountSlot κ i k + r = mountSlot κ i o by unfold mountSlot;omega,
    show mountSlot κ j k + r = mountSlot κ j o by unfold mountSlot at *;omega,a.tip c h,a.tip c y]

end Charted
end NR53.Repair.Actual.Middle.Veil
