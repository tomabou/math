import NR15.Tier.CwStorm
import NR15.Tier.XcTick
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle.Veil.Pinnacle.Express
open NR53 NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred
open Phys Phys.Reader Phys.Reader.Collect Branched Rescan.Period
open Actual.Forest NR15 NR15.Root NR15.Flag NR15.Flag.RT
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n : ℕ} [NeZero n]
    {κ κ' η : Replace.Packet F} {i j t : Fin n} {b k o l d : ℕ}
    {χ : Fin n → Bool} {p q s π π' : Fin n → ℤ} {r : Bool}
    {α β : Spin.Structure (Fin n)} {γ ζ : Upper (Fin n)}
    {P Q : FamilyOut F (Fin n)} {A₀ A₁ B₀ C₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
    {root : Fin n → Fin n} {X Y Δ : Set (Fin n)} {fees : Mem ℤ}
    {rel : Fin n → Fin n → Prop} {gate : Set (Fin n) → Prop}
    {K H₀ : Form F (Fin n → F)} {σ : Session F (Fin n)}
    {J : Matrix (Fin n) (Fin n) F}

open Actual.Middle.Veil.Prefixes
variable {τ : Fin n → ℤ} {ρ : Fin n → Fin n}



open Finset Front NR15.Watch NR15.Tier.Track
variable {w : Set (Fin n) → Bool → Prop} {z y : Cabinet F} {h : Pile F} {t₀ T : ℕ}

def amount (n : ℕ) [NeZero n] (κ : Replace.Packet F) (χ : Fin n → Bool)
    (w : Set (Fin n) → Bool → Prop) (i : Fin n) :=
  ∑ k ∈ Finset.range κ.1, if i ∈ Old.area n κ k ∧ w (Old.area n κ k) (χ (Old.pin n κ k))
    then (κ.2.1.2 k).2.2.2.1.toNat else 0

namespace Span

def minutes (κ : Replace.Packet F) (χ : Fin n → Bool) (w : Set (Fin n) → Bool → Prop)
    (i : Fin n) (z : Cabinet F) (k : ℕ) :=
  if i ∈ Old.area n κ k ∧ w (Old.area n κ k) (χ (Old.pin n κ k)) then
    Ico (Watch.bottom (piles n z i) (mountSlot κ i k)) (Watch.roof (piles n z i) (mountSlot κ i k))
  else ∅

def hours (κ : Replace.Packet F) (χ : Fin n → Bool) (w : Set (Fin n) → Bool → Prop)
    (i : Fin n) (z : Cabinet F) :=
  (range κ.1).biUnion (minutes κ χ w i z)

theorem roof_height (u : k ≤ h.2.1) :
    Watch.roof h k = Watch.bottom h k + Glass.heightAt h k := by
  unfold Watch.roof Glass.heightAt
  split
  · subst k
    exact Nat.add_comm _ _
  unfold Watch.bottom
  rw [sum_range_succ]

theorem roof_le (u : k ≤ h.2.1) : Watch.roof h k ≤ Repair.length h := by
  unfold Watch.roof
  split
  · exact le_rfl
  change Watch.bottom h _ ≤ h.1 + Watch.bottom h _
  exact le_trans (sum_le_sum_of_subset (range_mono (show k+1 ≤ h.2.1 by omega))) (Nat.le_add_left _ _)

variable (a : Charted n κ χ z)
include a

theorem mem (u : k < κ.1) :
    t₀ ∈ minutes κ χ w i z k ↔
    i ∈ Old.area n κ k ∧ w (Old.area n κ k) (χ (Old.pin n κ k)) ∧
    Watch.Tick (piles n z i) (mountSlot κ i k) t₀ := by
  rw [minutes]
  split
  · rename_i h
    rw [mem_Ico]
    exact ⟨fun y => ⟨h.1,h.2,Nat.succ_pos _,a.fit u h.1,Int.ofNat_le.mpr y.1,Int.ofNat_lt.mpr y.2⟩,
      fun y => ⟨Int.ofNat_le.mp y.2.2.lo,Int.ofNat_lt.mp y.2.2.hi⟩⟩
  rename_i h
  exact iff_of_false (notMem_empty _) (fun y => h ⟨y.1,y.2.1⟩)

theorem card :
    (hours κ χ w i z).card = amount n κ χ w i := by
  unfold hours amount
  rw [card_biUnion]
  · refine sum_congr rfl fun k hk => ?_
    rw [minutes]
    split
    · rename_i v
      rw [Nat.card_Ico,roof_height (a.fit (mem_range.mp hk) v.1),
        Nat.add_sub_cancel_left,a.tall_at (mem_range.mp hk) v.1]
    rfl
  intro k x o y ne
  refine Finset.disjoint_left.mpr fun t p q => ?_
  obtain ⟨e,_,u⟩ := (mem a (mem_range.mp x)).mp p
  obtain ⟨f,_,v⟩ := (mem a (mem_range.mp y)).mp q
  have h := NR15.Radius.Tick.unique u v
  rcases lt_or_gt_of_ne ne with l|l
  · exact (Charted.strict l e).ne h
  exact (Charted.strict l f).ne h.symm

theorem at_time :
    t₀ ∈ hours κ χ w i z ↔
    ∃ k < κ.1, i ∈ Old.area n κ k ∧ w (Old.area n κ k) (χ (Old.pin n κ k)) ∧
    Watch.Tick (piles n z i) (mountSlot κ i k) t₀ := by
  rw [hours,mem_biUnion]
  exact ⟨fun ⟨k,x,e⟩ => ⟨k,mem_range.mp x,(mem a (mem_range.mp x)).mp e⟩,
    fun ⟨k,x,e⟩ => ⟨k,mem_range.mpr x,(mem a x).mpr e⟩⟩

theorem bound (v : t₀ ∈ hours κ χ w i z) : t₀ < Repair.length (piles n z i) := by
  obtain ⟨k,u,e,_,h⟩ := (at_time a).mp v
  exact (Int.ofNat_lt.mp h.hi).trans_le (roof_le (a.fit u e))
end Span
end NR53.Repair.Actual.Middle.Veil.Pinnacle.Express
