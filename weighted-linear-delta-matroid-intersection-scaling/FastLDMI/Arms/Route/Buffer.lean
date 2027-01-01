import FastLDMI.Arms.Route.Found
import FastLDMI.Blocking.FixedTask

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Arms.Route
open TF Coordinates Polar Dag

variable {T I K : Type} [DecidableEq T] [DecidableEq I]
    [Fintype T] [Fintype I] [Field K]
    {B : Mat (Axes T I) K} {l r : T} {live t : Finset T}
    {a b : Finset I} {s u : Finset (I ⊕ I)}

open Blocking MM
noncomputable section

variable {tt : Axis T} {ii : Axis I} {Z : List (Pair I)}
    {n m k b' : ℕ} {D : Splitter (Pair I) K}

/-! # Converting between physical masks and the sparse route data -/

def openList (d : Axis I) (a : Finset I) :=
  Blocking.Emit.scan d (Cells.atMask a)

theorem openList_spec (d : Axis I) (a : Finset I) :
    (openList d a).value = order d a ∧
    (openList d a).cost ≤ 6+11*(Fintype.card I) := by
  have h := Blocking.Emit.Seq.select_le (T := 1) (Cells.atMask a) d.indices
    (fun i => decide (i ∈ a)) (fun _ => rfl) (fun _ => le_rfl)
  refine ⟨h.1,?_⟩
  have y := (Blocking.Emit.scan_le (n := 1) d (Cells.atMask a) (fun _ => le_rfl)).2.2
  rwa [d.length_eq] at y

def close (ii : Axis I) (Z : List (Pair I)) :=
  Cells.mask ii (fun i =>
    let t := Coordinates.seek (inl i) Z
    (⟨decide (t.result < Z.length),t.time+steps [.read,.read,.jump,.read,.read,.jump,.write]⟩ :
      MM.Result Bool))

theorem close_spec (ii : Axis I) (w : Z.Nodup) :
    (close ii Z).value = decode Z.toFinset ∧
    (close ii Z).cost ≤ 8+(17+10*Fintype.card (Pair I))*Fintype.card I := by
  have k : Z.length ≤ Fintype.card (Pair I) :=
    (List.toFinset_card_of_nodup w).symm.le.trans (card_le_univ _)
  have t (i : I) : (Coordinates.seek (inl i) Z).time+7 ≤ 10+10*Fintype.card (Pair I) :=
    by have := seek_time (inl i) Z;omega
  obtain ⟨r,u⟩ := Cells.mask_spec ii (fun i =>
    let y := Coordinates.seek (inl i) Z
    (⟨decide (y.result < Z.length),y.time+7⟩ : MM.Result Bool)) t
  constructor
  · ext i
    unfold close
    apply (r i).trans
    simp [decode,seek_result,List.idxOf_lt_length_iff]
  rw [ii.length_eq,← add_assoc] at u
  exact u

def copyTable (ii : Axis I) (B : Mat (Axes T I) K) :=
  AxisPivot.table (ii.sum ii) (fun i j =>
    (⟨B (inr i) (inr j),steps [.read,.write,.read,.write,.read,.read]⟩ : MM.Result K))

def copyRow (ii : Axis I) (B : Mat (Axes T I) K) (l : T) :=
  Blocking.Emit.fill (ii.sum ii) 0 (fun i =>
    (⟨B (inl l) (inr i),steps [.read,.write,.read,.write,.read,.read]⟩ : MM.Result K))

omit [Fintype T] [DecidableEq T] in
theorem copied_table (ii : Axis I) (B : Mat (Axes T I) K) :
    (copyTable ii B).value = interior B ∧
    (copyTable ii B).cost ≤ 26*(Fintype.card (Pair I)+1)^2 := by
  have z := AxisPivot.table_spec (ii.sum ii)
    (fun i j => (⟨B (inr i) (inr j),6⟩ : MM.Result K)) (interior B)
    (k := 6) (fun _ _ => rfl) (fun _ _ => le_rfl)
  rw [Axis.length_eq] at z;exact z

omit [Fintype T] [DecidableEq T] in
theorem copied_row (ii : Axis I) (B : Mat (Axes T I) K) (l : T) :
    (copyRow ii B l).value = source B l ∧
    (copyRow ii B l).cost ≤ 8+13*Fintype.card (Pair I) := by
  have z := Blocking.Emit.fill_spec (ii.sum ii) 0
    (fun i => (⟨B (inl l) (inr i),6⟩ : MM.Result K)) (source B l) (n := 6)
    (fun _ => rfl) (fun _ => le_rfl)
  rw [Axis.length_eq] at z;exact z

end
end FastLDMI.Arms.Route
