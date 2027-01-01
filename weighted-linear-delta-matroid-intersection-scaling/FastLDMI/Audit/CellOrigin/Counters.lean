import FastLDMI.Audit.CellOrigin.Trace
import FastLDMI.Audit.Closures.Interval
import FastLDMI.Tier.Visible.Reset

/-!
# Clearing a row and column without building an ordinal list

Only a cursor and a remaining count are used to enumerate this interval.
The two numbers are updated one step at a time. The edits take place in
the same descending order as the original right folds.
-/

open LDMI Matrix
namespace FastLDMI.Audit.CellOrigin
open Tier Pulse

noncomputable section
variable {V K A : Type} [DecidableEq V] [Field K] {k m : ℕ}
open Isolated Intervals

namespace Counters

def walk (f : Fin m → A → Pulse A) (x : A) :
    (k i : ℕ) → i + k ≤ m → Trace A
  | 0,_,_ => ⟨x,[.single .compare,.single .branch,.single .load]⟩
  | k+1,i,h =>
    let q := walk f x k (i+1) (by omega)
    let p := f ⟨i,by omega⟩ q.val
    ⟨p.val,[.single .compare,.single .branch,.single .arithmetic,
      .single .arithmetic,.single .store] ++ q.items ++
       [.single .load,.single .jump,.call p]⟩

theorem walk_exact (f : Fin m → A → Pulse A) (x : A) (k i : ℕ) (h : i+k ≤ m) :
    let q := walk f x k i h
    let p := roll (Intervals.span m k i h) ref x f
    q.val = p.val ∧ q.time = p.time := by
  induction k generalizing i with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    obtain ⟨v,t⟩ := ih (i+1) (by omega)
    rw [walk,Intervals.succ,roll]
    simp only [v,ref_val,ref_time]
    refine ⟨trivial,?_⟩
    unfold Trace.time at t ⊢
    simp only [List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,
      List.sum_nil,Piece.ticks,t]
    omega

def range (m : ℕ) (f : Fin m → A → Pulse A) (x : A) : Trace A :=
  let a := walk f x m 0 (Nat.zero_add m).le
  ⟨a.val,.single .load :: .single .literal :: a.items⟩

theorem range_exact (f : Fin m → A → Pulse A) (x : A) :
    let q := range m f x
    let p := roll (Emit.ordinal m).indices ref x f
    q.val = p.val ∧ q.time = 2+p.time := by
  have a := walk_exact f x m 0 (Nat.zero_add m).le
  rw [Intervals.all] at a
  refine ⟨a.1,?_⟩
  change 1+(1+(walk f x m 0 (Nat.zero_add m).le).time) =
    2+(roll (List.finRange m) ref x f).time
  rw [a.2,← Nat.add_assoc]

open Rectangular Visible

def clear (v : Fin m) (C : Matrix (Fin m) (Fin m) K) := do
  let u ← paid (Pulse.cons v [])
  let R ← range m (editAt zeroCell v) C
  range m (editLine zeroCell u) R

theorem clear_fits (v : Fin m) (C : Matrix (Fin m) (Fin m) K) :
    Fits (clear v C) (Visible.clear v C) := by
  obtain ⟨e,t⟩ := range_exact (editAt zeroCell v) C
  obtain ⟨j,b⟩ := range_exact (editLine zeroCell [v]) (editLine zeroCell
    (Emit.ordinal m).indices v C).val
  have h : (edit zeroCell [v] (Emit.ordinal m).indices C).val =
      (editLine zeroCell (Emit.ordinal m).indices v C).val := rfl
  have c : (edit zeroCell [v] (Emit.ordinal m).indices C).time =
      10+(editLine zeroCell (Emit.ordinal m).indices v C).time := rfl
  change _ = (editLine zeroCell (Emit.ordinal m).indices v C).val at e
  change _ = 2+(editLine zeroCell (Emit.ordinal m).indices v C).time at t
  simp only [Fits,clear,Visible.clear,next_val,next_time,paid_val,paid_time,
    bind_val,bind_time,Pulse.cons,ref_val,ref_time,e,t,j,b,h,c]
  exact ⟨rfl,by unfold edit;omega⟩

end Counters

end
end FastLDMI.Audit.CellOrigin
