import NR15.Flag.MacroGrant
import NR15.Tier.WqPass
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

structure Rebase (x y : Refill.File F) (e : Fin n ≃ Fin n) [NeZero n] : Prop where
  slots : Crop.Slots e.toEmbedding (orderTag n x.tape) (orderTag n y.tape)
  rated : Vote.Rated x n
  prices : ∀ i, x.table.2 (e i).val = y.table.2 i.val

namespace Rebase
variable (w : Rebase x y e)
include w

theorem count : y.count = x.count := w.slots.length

theorem related (h : k < y.count) : Vote.Match x y e.toEmbedding k k := by
  have t := h.trans_eq w.count
  refine ⟨w.slots.zone k t,fun j _ => e.surjective j,?_,(w.slots.time k t).symm⟩
  intro i
  refine ⟨w.slots.pin k t i,?_⟩
  intro v
  obtain ⟨j,b⟩ := e.surjective (Old.pin n x.tape k)
  have p : (x.flags k).1 = (e j).val := (w.rated.names _ t).trans (congrArg Fin.val b.symm)
  have r : (y.flags k).1 = j.val := w.slots.pin _ t j p
  rw [Fin.ext (r.symm.trans v)] at p
  exact p

theorem vectors (h : k < y.count) (i : Fin n) : y.vectors k i.val = x.vectors k (e i).val := by
  have t := h.trans_eq w.count
  have a : (orderTag n x.tape).col k (e i) = x.vectors k (e i).val :=
    rectangle_in x.vectors t (e i).isLt
  have b : (orderTag n y.tape).col k i = y.vectors k i.val :=
    rectangle_in y.vectors h i.isLt
  exact b.symm.trans ((w.slots.row k t i).trans a)

theorem sync (p : ∀ i ∈ Z, ∀ j ∈ Z, e i < e j ↔ i < j) (h : k ≤ y.count) :
    Vote.Sync x y e.toEmbedding Z k k := by
  induction k with
  | zero =>
    refine ⟨fun i _ => w.prices i,fun _ _ => rfl,fun _ _ => Iff.rfl,?_⟩
    intro i a j b
    rw [Vote.rank_zero,Vote.rank_zero,Vote.rank_zero,Vote.rank_zero]
    change e i ≤ e j ↔ i ≤ j
    rw [← not_lt,← not_lt,p j b i a]
  | succ k ih => exact (ih (by omega)).step ((show k < y.count from h).trans_eq w.count) h (w.related h)

theorem local_sync (h : k < y.count) (i : Fin n) :
    Vote.Sync x y e.toEmbedding {i} k k :=
  w.sync (by rintro _ rfl _ rfl;simp) h.le

theorem priority : Restitch.Priority y n := by
  intro k h j r i a b d z l
  have u := w.local_sync h i
  have v := w.local_sync h j
  have p := w.related h
  have x₀ : i ∈ ({i} : Set (Fin n)) := rfl
  have y₀ : j ∈ ({j} : Set (Fin n)) := rfl
  apply (v.fave _ y₀).mp
  refine w.rated.fair.priority k (h.trans_eq w.count) _ ((p.pin _).mpr r) _
    ((p.area _).mp a) ((u.fave _ x₀).mpr b) ?_ ?_ ?_
  · rw [u.price _ x₀,v.price _ y₀,d]
  · exact fun g => z ((w.vectors h i).trans g)
  rw [v.size _ y₀,u.size _ x₀];exact l

theorem wins (h : k < y.count)
    (ordered : ∀ i j : Fin n, ¬ν i → ¬ν j → (e i < e j ↔ i < j))
    (calm : Pine.Calm ν (Old.area n y.tape k))
    (named : ∃ j ∈ Old.area n y.tape k, (y.flags k).1 = j.val) :
    Cedar.Wins y n k := by
  intro j b i a d z
  have ij : j ∈ Old.area n y.tape k := by
    obtain ⟨m,v,q⟩ := named
    rwa [← show m = j from Fin.ext (q.symm.trans b)]
  have s := w.sync (Z:=Old.area n y.tape k)
    (fun x r y t => ordered x y (calm _ r) (calm _ t)) h.le
  have p := w.related h
  apply (s.high a ij).mp
  refine w.rated.wins k (h.trans_eq w.count) _ ((p.pin _).mpr b) _
    ((p.area _).mp a) ?_ ?_
  · rw [s.price _ a,s.price _ ij,d]
  exact fun g => z ((w.vectors h i).trans g)

end Rebase
end NR15.Flag.Macro
