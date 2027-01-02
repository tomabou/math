import NR15.Flag.MacroRebase
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Macro
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Old
open Matrix Finset Skew Wedge Front Phys Branched Branched.Refill Packing
open Wedge.Spin Branched.Restitch NR15.Root NR15.Cedar NR15.Canopy
open NR53.Repair.Actual.Middle.Veil.Prefixes
open scoped Classical

variable {F : Type} [Field F] [DecidableEq F] {n k l t m N H lo : ℕ} [NeZero n]
  {x y : Refill.File F} {i j : Fin n} {ν : Fin n → Prop} {π : Fin n → ℤ}
  {κ η : Replace.Packet F} {e : Fin n ≃ Fin n} {Z R : Set (Fin n)} {lit : Mem Bool}

structure Rename (κ η : Replace.Packet F) (e : Fin n ≃ Fin n) (ν : Fin n → Prop)
    (Z : Set (Fin n)) (π : Fin n → ℤ) [NeZero n] : Prop where
  slots : Crop.Slots e.toEmbedding (orderTag n κ) (orderTag n η)
  rated : Weave.Rated n κ Z π
  sorted : Canopy.Sorted n κ
  ordered : ∀ i j : Fin n, ¬ν i → ¬ν j → (e i < e j ↔ i < j)
  named : ∀ k < κ.1, ∃ i ∈ Old.area n κ k, (κ.2.1.2 k).1 = i.val

namespace Rename
variable (w : Rename κ η e ν Z π)
include w

theorem count : η.1 = κ.1 := w.slots.length

theorem area (b : k < η.1) (i : Fin n) : i ∈ Old.area n η k ↔ e i ∈ Old.area n κ k :=
  w.slots.zone _ (b.trans_eq w.count) i

theorem data (b : k < η.1) : ∃ i ∈ Old.area n η k, (η.2.1.2 k).1 = i.val := by
  obtain ⟨j,h,p⟩ := w.named k (b.trans_eq w.count)
  obtain ⟨i,rfl⟩ := e.surjective j
  exact ⟨i,(w.area b i).mpr h,w.slots.pin _ (b.trans_eq w.count) i p⟩

theorem top (b : t ≤ η.1) (h : Cedar.Top n η t k) : Cedar.Top n κ t k := by
  refine ⟨h.bound,?_⟩
  intro l u g
  apply Set.disjoint_left.mpr
  intro j a c
  obtain ⟨i,rfl⟩ := e.surjective j
  exact Set.disjoint_left.mp (h.end_at _ u g)
    ((w.area (h.bound.trans_le b) i).mpr a) ((w.area (g.trans_le b) i).mpr c)

theorem earlier (h : Pine.Calm ν R) : Pine.Earlier n η R η.1 := by
  intro t k l b x y d a c
  have m : Cedar.Marked n κ t := by
    rw [w.count] at b
    exact ⟨fun _ _ p x y => w.sorted _ _ p x (y.trans_le b),fun _ q => w.named _ (q.trans_le b)⟩
  obtain ⟨j,g,v⟩ := (w.top b x).larger (w.top b y) d m
  obtain ⟨i,rfl⟩ := e.surjective j
  have p := (w.area (x.bound.trans_le b) i).mpr g
  refine ⟨i,p,fun j q => ?_⟩
  exact (w.ordered j i (h _ (c q)) (h _ (a p))).mp
    (v _ ((w.area (y.bound.trans_le b) j).mp q))

theorem rebase (c : y.tape = η) (b : ∀ i, e i ∈ Z → y.table.2 i.val = π (e i)) :
    Rebase (replica n (fun j => y.table.2 (e.symm j).val) κ) y e := by
  let r := fun j => y.table.2 (e.symm j).val
  have p (i : Fin n) : (replica n r κ).table.2 i.val = r i := dite_eq_left i.isLt
  refine ⟨?_,w.rated _ rfl ?_,fun i => (p (e i)).trans (by simp [r])⟩
  · rw [c];exact w.slots
  intro j h
  obtain ⟨i,rfl⟩ := e.surjective j
  rw [p,show r (e i) = y.table.2 i.val by simp [r]]
  exact b i h

theorem preferred : Preferred n η (e ⁻¹' Z) (π ∘ e) := by
  intro y c d
  exact (w.rebase c d).priority

theorem rules : Matching.Rules n N H lo η lit (π ∘ e) ν := by
  constructor
  · exact fun _ g => w.earlier (quiet_iff.mp g.2.2)
  intro k g
  have v := w.rebase (y:=replica n (π ∘ e) η) rfl (fun i _ => dite_eq_left i.isLt)
  exact v.wins g.1 w.ordered (quiet_iff.mp g.2.2) (w.data g.1)

end Rename
end NR15.Flag.Macro
