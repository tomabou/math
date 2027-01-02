import NR15.Tier.VdMount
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


theorem Pass.mounted (v : Pass n T z y) (a : Charted n κ χ z) (b : Charted n κ' χ₁ y)
    (p : ∀ i, TrueDepth (piles n z i)) (u : k < κ.1) (x : i ∈ Old.area n κ k)
    (h : longZone κ i k T) : ∃ o, Mount n κ κ' k o := by
  have w := v.entry a p u x h
  obtain ⟨o,g,l,t⟩ := b.event (k:=mountSlot κ i k) (Nat.succ_pos _) w.held
  have r (j : Fin n) (c : j ∈ Old.area n κ k) :
      j ∈ Old.area n κ' o ∧ mountSlot κ j k = mountSlot κ' j o := by
    have s := (w.aligned _ _).mp (a.align u x c)
    rw [t] at s
    exact b.marked g l (Nat.succ_pos _) s
  have eq : Old.area n κ k = Old.area n κ' o := by
    refine Set.Subset.antisymm (fun j c => (r j c).1) ?_
    intro j c
    have s := b.align g l c
    rw [← t] at s
    exact (a.marked u x (Nat.succ_pos _) ((w.aligned _ _).mpr s)).1
  refine ⟨_,u,g,eq,?_,?_,?_,fun _ c => (r _ c).2⟩
  · apply Fin.ext
    rw [← a.tip u x,← b.tip g l,w.pointer,t]
  · rw [← a.tall_at u x,← b.tall_at g l,w.height,t]
  funext j
  by_cases c : j ∈ Old.area n κ k
  · have e := v.entry a p u c (by unfold longZone;rw [← a.same_count u x c];exact h)
    rw [← a.delta_at u c,← b.delta_at g (r j c).1,e.entry,(r j c).2]
  rw [not_ne_iff.mp (mt (a.tape.inside _ u j) c)]
  rw [eq] at c
  exact (not_ne_iff.mp (mt (b.tape.inside _ g j) c)).symm

def Held (n : ℕ) [NeZero n] (κ κ' : Replace.Packet F) (p : Fin n → ℕ) : Prop :=
  ∀ k < κ.1, ∀ i ∈ Old.area n κ k, mountSlot κ i k ≤ p i → ∃ o, Mount n κ κ' k o

theorem Pass.held (v : Pass n T z y) (a : Charted n κ χ z) (b : Charted n κ' χ₁ y)
    (p : ∀ i, TrueDepth (piles n z i)) : Held n κ κ' (fun i => depthOf z i - (2*T+2)) := by
  intro k u i x w
  have r := a.above_eq u x
  have t : 0 < mountSlot κ i k := Nat.succ_pos _
  exact v.mounted a b p u x (by unfold longZone;dsimp only at w;omega)

end Prefixes
end NR53.Repair.Actual.Middle.Veil
