import Rank2.Forest.BristlePoll
import Rank2.Forest.Component
import Rank2.OnlineBundle.Family
import Rank2.OnlineFast.Schedule

set_option autoImplicit false
noncomputable section
namespace Rank2.OnlineShelf
open Online Online.Ordinal
open Forest Forest.Bristle Forest.Space Meso.Delay Code Run Internal Internal.Bundle
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}
open scoped Classical
variable {p : ℕ} {Y : Memory m p}


def root (Y : Memory m p) (i : Y.nodes) := (Y.forest.tree i).root.val

theorem unique (Y : Memory m p) : Function.Injective (root Y) := by
  intro i j h
  have hi := (Y.forest.tree i).mem
  have he : (Y.forest.tree i).root = (Y.forest.tree j).root := Fin.ext h
  rw [he] at hi
  exact Y.cover.unique hi (Y.forest.tree j).mem

def locate (Y : Memory m p) (S : Finset Y.nodes) (i : ℕ) : Option Y.nodes :=
  if h : ∃ j ∈ S, root Y j = i then some h.choose else none

theorem located {S : Finset Y.nodes} {i : ℕ} {j : Y.nodes} :
    locate Y S i = some j ↔ j ∈ S ∧ root Y j = i := by
  unfold locate
  split
  · next h =>
    rw [Option.some.injEq]
    constructor
    · rintro rfl
      exact h.choose_spec
    · exact fun h' => unique Y (h.choose_spec.2.trans h'.2.symm)
  · next h =>
    exact iff_of_false (by simp) fun hj => h ⟨j,hj⟩

theorem live {Y : Memory m p} (S : Finset Y.nodes) {j : Y.nodes} (hj : j ∈ S) : locate Y S (root Y j) = some j :=
  located.mpr (show j ∈ S ∧ root Y j = root Y j from ⟨hj,rfl⟩)

theorem bounds (m : ℕ) :
    m ≤ 2^OnlineFast.depth 2 m ∧ 2^OnlineFast.depth 2 m ≤ 2*(m+1) := by
  by_cases h : m = 0
  · subst m;decide
  have he := OnlineFast.depth_bounds (k:=2) (by decide) (Nat.pos_of_ne_zero h)
  rw [OnlineFast.span_pow] at he
  omega

theorem fits (Y : Memory m p) (j : Y.nodes) :
    root Y j < 0+2^OnlineFast.depth 2 m :=
  lt_of_lt_of_le (Y.forest.tree j).root.isLt (by rw [zero_add];exact (bounds m).1)

abbrev Faces (Y : Memory m p) (r : Bristle.Index Y) (j : Y.nodes) :=
  Mat (Line (count (Y.forest.set j))) (Line (r j).1)

def wire (Y : Memory m p) (r : Bristle.Index Y) : Option Y.nodes → Wire
  | none => Mat (Fin 0) (Fin 0)
  | some j => Faces Y r j

abbrev Cells (Y : Memory m p) (r : Bristle.Index Y) (S : Finset Y.nodes) :=
  OnlineBundle.tree (fun i => wire Y r (locate Y S i)) (OnlineFast.depth 2 m) 0

def columns (Y : Memory m p) (r : Bristle.Index Y) (j : Y.nodes) (l : Line (r j).1) :=
  if l.2 = 0 then (r j).2 l.1 else Meso.Cache.rep Y ((r j).2 l.1)

def fetch (q : Handler m n p a) (r : Bristle.Index Y) :
    ∀ u, Code (Held m n p a) (wire Y r u)
  | none => .matrix fun _ _ => .lit false
  | some j =>
    q.part (4*count (Y.forest.set j)) _ _
      (atLine (Component.points (Y.forest.set j))) (columns Y r j)

def collect (q : Handler m n p a) (r : Bristle.Index Y) (S : Finset Y.nodes) :
    Code (Held m n p a) (Cells Y r S) :=
  OnlineBundle.bundle (fun i => fetch q r (locate Y S i)) (OnlineFast.depth 2 m) 0

def value [Field K] (C : Mid m K) (r : Bristle.Index Y) :
    ∀ u, (wire Y r u) K
  | none => fun _ _ => 0
  | some j => C.submatrix (atLine (Component.points (Y.forest.set j))) (columns Y r j)

def array [Field K] (C : Mid m K) (r : Bristle.Index Y) (S : Finset Y.nodes) :
    (Cells Y r S) K :=
  OnlineBundle.data (fun i => value C r (locate Y S i)) (OnlineFast.depth 2 m) 0

end Rank2.OnlineShelf

