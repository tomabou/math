import GMP.Queries.Tracks.Picture

/-!
# The motion identity for all the short-interval channels

An individual physical query can be evaluated using the current
ranks, while the search for a candidate uses only the old ranks.
Each of the two ends may have been reordered.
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

variable {l : Ledger G} {e : Sides} {C : ℕ} {f : Badge → Bit}

def score (l : Ledger G) (z : Rays) (u : Badge) :=
  contacts ((tokens 2 u.2.2).map (l.pos l.time)) ((tokens 3 z).map (l.pos l.time))

theorem moving {w : Rays} (ad : Admitted l e C L P) (hi : i ≤ l.time)
    (lane : c < C) (off : Classes.family c = false) (valid : Within 3 w (room n m))
    (eq : ∀ j, P (c,j) → f j = score l w j) :
    Lift (changes C l i) c L ((picture e C).items l i c)
      (tokens 3 (applyRanks (rank (room n m) (l.pos i)) 3 w)) P f := by
  have on (j) (hj : P (c,j)) : Within 2 j.2.2 (room n m) :=
    ((ad _ hj).2.2 i hi).1
  have a := swaps_lift (P := P) (r := f) (ts := fun j => tokens 2 j.2.2)
    (qs := tokens 3 w) (l.real i hi) (l.real _ le_rfl) lane on valid eq
  have ok (j) (hj : P (c,j)) : ∀ y ∈ (tokens 2 j.2.2).map (l.pos i), y < room n m := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
    exact (l.real i hi).ordered.bound (on _ hj _ hz)
  have b := a.extend (U := changes C l i) ok (fun _ v => v) L
  apply b.perm
  · intro j hj
    exact tokens_perm (u := j) (A := l.pos i) off (on _ hj)
  · exact List.Perm.of_eq (apply_valid (f := l.pos i) (d := 3) (y := w) valid)

theorem stationary {w : Twins} (on : Classes.family c = true)
    (eq : ∀ j, P (c,j) → f j = atClass j.2.1 w.1 + atClass j.2.1 w.2) :
    Lift (changes C l i) c L ((picture e C).items l i c)
      (tokens 3 (request w)) P f := by
  apply Lift.static
  intro j hj
  have key : (picture e C).items l i c j = tokens 2 (tag j.2.1) := by
    change tokens 2 (coordinates (room n m) (l.pos i) (c,j)) = _
    simp [coordinates,on]
  rw [key,class_sum]
  exact eq _ hj

end GMP.Queries.Tracks
