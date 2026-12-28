import GMP.Queries.Ranks.Factory
import GMP.Tour.History.Append

/-!
# Looking up the rank at an earlier date

The temporary date field is restored after the lookup. A coordinate
outside the token range maps to zero even in a malformed row. Thus
inactive rows can safely be passed to the same calendar routines.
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

open GMP.Reduction.ArrayCode (keep)

abbrev Ask (d : ℕ) := Data × ℕ × Tuple d

def past (z : Data × ℕ × ℕ) := keep z.1 (History.lookup z.1 z.2.1 z.2.2)

def point (z : Data × ℕ × ℕ) :=
  branch (Cost.lt z.2.2 z.1.1.2.2.1) (fun _ => past z) (fun _ => ret (z.1,0))

theorem past_checked : Checked Bit past := by
  have mv : Move Bit (fun z : Data × ℕ × ℕ =>
    (z.1.1.2.2.2.2,((z.1.1.1,z.1.1.2.1,z.1.1.2.2.1,z.1.1.2.2.2.1,z.2.1),z.1.2),z.2.2)) :=
    by certify_cost
  have back : Move Bit (fun z : ℕ × (Data × ℕ) × ℕ =>
    (((z.2.1.1.1.1,z.2.1.1.1.2.1,z.2.1.1.1.2.2.1,z.2.1.1.1.2.2.2.1,z.1),
      z.2.1.1.2),z.2.2)) := by certify_cost
  have h := Checked.input mv (.output (.frame (checkedCurrent (F := Bit))) back)
  exact h

theorem point_checked : Checked Bit point := by
  unfold point
  certify_cost [past_checked]

def rank (L : ℕ) (r : ℕ → ℕ) (x : ℕ) := if x < L then r x else 0

theorem point_spec (e : Snapshot G Q bits t rot s a D) (hi : i ≤ t) (x : ℕ) :
    Port.result (point (D,i,x)) D (rank (room n m) (a i) x) (travelCost bits+5) := by
  have ok := e.lookup_spec hi
  by_cases hx : x < room n m
  · simp only [Port.result,point,past,GMP.Reduction.ArrayCode.keep,Cost.lt,branch,e.header,decide_eq_true_eq,
      hx,↓reduceIte,rank,ok.value _ hx]
    have := ok.price _ hx
    exact ⟨trivial,by omega⟩
  · simp [Port.result,point,Cost.lt,branch,e.header,hx,ret,rank]

theorem rank_lt (e : Snapshot G Q bits t rot s a D) (hi : i ≤ t) (x : ℕ) :
    rank (room n m) (a i) x < room n m := by
  unfold rank
  split
  · exact e.ready.bound _ hi _ (by assumption)
  · unfold room; omega

end GMP.Queries.Tracks
