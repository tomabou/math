import GMP.Queries.Tracks.Tuple
import GMP.Tour.Cuts

/-!
# Ordering pairs of coordinates

The two coordinates of an end can be sorted locally. The permutation
of the four tokens preserves the value of any sum of unary functions
and therefore also the correction in a calendar interval.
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

abbrev Pairs := Chord × Chord

def ordered (x : Chord) : Chord := (min x.1 x.2,max x.1 x.2)

def order (x : Pairs) : Pairs := (ordered x.1,ordered x.2)

def sort (x : Chord) : Run Chord :=
  branch (Cost.lt x.2 x.1) (fun _ => ret (x.2,x.1)) (fun _ => ret x)

def sortBoth (x : Pairs) : Run Pairs :=
  Cost.bind (sort x.1) fun y => Cost.bind (sort x.2) fun z => ret (y,z)

theorem sort_expr : Expr Bit sort := by certify_cost
theorem sortBoth_expr : Expr Bit sortBoth := by certify_cost [sort_expr]

theorem sort_eq (x : Chord) : sort x = (ordered x,2) := by
  rcases le_or_gt x.1 x.2 with h|h
  · simp [sort,Cost.lt,branch,ret,not_lt.mpr h,ordered,min_eq_left h,max_eq_right h]
  · simp [sort,Cost.lt,branch,ret,h,ordered,min_eq_right h.le,max_eq_left h.le]

theorem sortBoth_eq (x : Pairs) : sortBoth x = (order x,6) := by
  simp only [sortBoth,sort_eq,Cost.bind,ret,order]

theorem ordered_le (x : Chord) : (ordered x).1 ≤ (ordered x).2 :=
  (min_le_left _ _).trans (le_max_left ..)

theorem perm_one (x : Chord) : (tokens 1 (ordered x)).Perm (tokens 1 x) := by
  change [min x.1 x.2,max x.1 x.2].Perm [x.1,x.2]
  rcases le_total x.1 x.2 with h|h
  · rw [min_eq_left h,max_eq_right h]
  · rw [min_eq_right h,max_eq_left h]
    exact List.Perm.swap _ _ _

theorem perm (x : Pairs) : (tokens 2 (order x)).Perm (tokens 2 x) :=
  (perm_one x.1).append (perm_one x.2)

theorem apply_order (f : ℕ → ℕ) (x : Pairs) :
    (tokens 2 (order (applyRanks f 2 x))).Perm ((tokens 2 x).map f) := by
  rw [← apply_tokens f 2 x]
  exact perm _

def OneEnd (n : ℕ) (s : ℕ → Bool) (edge : Bool) (x : Chord) :=
  if edge then x.2 = partner (n+1) s x.1 else x.2 = n

def Legal (n m : ℕ) (s : ℕ → Bool) (edge : Bool) (x : Pairs) :=
  Within 2 x (room n m) ∧ OneEnd n s edge x.1 ∧ OneEnd n s edge x.2

theorem end_pair {A : ℕ → ℕ} (e : Realizes G s rot A) {x y : Chord}
    {b : Bool} (hx : x.1 < room n m) (hy : y.1 < room n m)
    (a : OneEnd n s b x) (d : OneEnd n s b y) :
    ¬ Crossing (ordered (A x.1,A x.2)) (ordered (A y.1,A y.2)) := by
  cases b
  · change x.2 = n at a
    change y.2 = n at d
    have := e.ordered.last
    have u := e.ordered.bound hx
    have v := e.ordered.bound hy
    rw [a,d]
    unfold Crossing ordered
    dsimp only
    omega
  · change x.2 = partner (n+1) s x.1 at a
    change y.2 = partner (n+1) s y.1 at d
    rw [a,d]
    exact e.tree.wiring.no_alternation e.rotation e.ordered hx hy

end GMP.Queries.Tracks
