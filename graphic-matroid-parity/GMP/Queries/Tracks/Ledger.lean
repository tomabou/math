import GMP.Queries.Tracks.Axes

/-!
# The portion of the tour history certified at a date

One newly appended atlas can be present before the controller
advances its clock. Every rank read in an older view remains
unchanged during that transition.
-/

namespace GMP.Queries.Tracks

open GMP.Cost GMP.Structures GMP.Tour GMP.Tour.History
open Anchor (Tuple tokens Within Item)
open Keys (Bit)
open Ranks (Port)
open GMP.Panels.Dispatch (Request)
open Levels

variable {n m Q bits d b h L t i j x : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : ℕ → Bool} {rot : ℕ → ℕ} {D : Data} {a : Times} {R E V : Type}
open Channels
open Ranks (RowAt ColAt CutAt)
variable {c : ℕ} {P : Item Badge → Prop} {r : GMP.Panels.Dispatch.Request} {u : Badge} {y : E}

structure Ledger (G : Instance (Fin n) (Fin m)) where
  time : ℕ
  rot : ℕ → ℕ
  tree : ℕ → ℕ → Bool
  pos : Times
  real : ∀ i ≤ time, Realizes G (tree i) rot (pos i)

namespace Ledger
variable {l l' : Ledger G} {ids : Array ℕ}

def Sees (l : Ledger G) (Q bits : ℕ) (D : Data) :=
  ∃ t s a, l.time ≤ t ∧ Snapshot G Q bits t l.rot s a D ∧
    ∀ i ≤ l.time, a i = l.pos i

structure Goes (l l' : Ledger G) (ids : Array ℕ) : Prop where
  time : l'.time = l.time+1
  rot : l'.rot = l.rot
  tree : ∀ i ≤ l.time, l'.tree i = l.tree i
  pos : ∀ i ≤ l.time, l'.pos i = l.pos i
  changes : Edits (2*m+n) (l.tree l.time) (l'.tree l'.time) ids

def Present (l : Ledger G) (Q bits : ℕ) (D : Data) :=
  Snapshot G Q bits l.time l.rot (l.tree l.time) l.pos D

theorem Present.sees (h : Present l Q bits D) : Sees l Q bits D :=
  ⟨_,_,_,le_rfl,h,fun _ _ => rfl⟩

theorem Goes.prepared (e : Goes l l' ids) (h : Sees l' Q bits D) : Sees l Q bits D := by
  obtain ⟨t,s,a,lt,snap,eq⟩ := h
  have le : l.time ≤ l'.time := e.time.ge.trans' (Nat.le_succ _)
  rw [e.rot] at snap
  exact ⟨t,s,a,le.trans lt,snap,fun i hi => (eq i (hi.trans le)).trans (e.pos i hi)⟩

theorem Sees.row (h : Sees l Q bits D) (i : ℕ) (hi : i ≤ l.time) (y : E)
    (z : Item Badge) :
    Port.result (readRow ((y,D),i,z)) (y,D) (coordinates (room n m) (l.pos i) z)
      (price 2 (travelCost bits)+14) := by
  obtain ⟨_,_,_,lt,snap,eq⟩ := h
  rw [← eq i hi]
  exact readRow_spec snap (hi.trans lt) y z

theorem Sees.ranks (h : Sees l Q bits D) (hi : i ≤ l.time) (d : ℕ) (x : Tuple d) :
    Port.result (Tracks.ranks d (D,i,x)) D (applyRanks (rank (room n m) (l.pos i)) d x)
      (price d (travelCost bits)) := by
  obtain ⟨_,_,_,lt,snap,eq⟩ := h
  rw [← eq i hi]
  exact ranks_spec snap (hi.trans lt) d x

theorem Sees.point (h : Sees l Q bits D) (hi : i ≤ l.time) (x : ℕ) (hx : x < room n m) :
    Port.result (Tracks.point (D,i,x)) D (l.pos i x) (travelCost bits+5) := by
  obtain ⟨_,_,_,lt,snap,eq⟩ := h
  have ok := point_spec snap (hi.trans lt) x
  rw [rank,ite_eq_left hx,eq _ hi] at ok
  exact ok

end Ledger
end GMP.Queries.Tracks
