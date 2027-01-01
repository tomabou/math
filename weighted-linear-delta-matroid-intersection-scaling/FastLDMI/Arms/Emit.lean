import FastLDMI.Arms.Compile
import FastLDMI.Micro.Scalar
import LDMI.Scale
set_option maxHeartbeats 1000000

/-! # Emitting the tier links by a scalar loop over entries

The track is passed as a pair of dense index arrays. Only single
array reads, scalar comparisons, tag splits and field operations
occur in the inner loop.
-/
open Finset LDMI Sum Matrix
namespace FastLDMI.Arms.Emit
open FastLDMI.Micro

variable {T G L A : Type} (K : Type) [Field K] [DecidableEq K]
    (tt : Axis T) (gg : Axis G) (ll : Axis L)

abbrev Data (G L : Type) := (L → G) × (L → ℕ)

def track (p : Data G L) : Track G L := ⟨p.1,p.2⟩

def headAt : Axes T L → Option L
  | inr (inl x) => some x
  | _ => none

def endAt : Axes T L → Option L
  | inr (inr x) => some x
  | _ => none

variable {K} {n : ℕ} {v : A → Axes T L}

def head (p : Code K n v) : Code K (n+20) (fun x => headAt (v x)) := by
  refine Code.asFunction (Code.cap (Code.cases p (.atom .no)
    (Code.cases (Code.right K A (L ⊕ L))
      ((Code.right K (A × (L ⊕ L)) L).use .yes) (.atom .no))) ?_) ?_
  · simp only [Atom.time]; omega
  intro x; rcases e : v x with _|(_|_) <;> rfl

def finish (p : Code K n v) : Code K (n+20) (fun x => endAt (v x)) := by
  refine Code.asFunction (Code.cap (Code.cases p (.atom .no)
    (Code.cases (Code.right K A (L ⊕ L))
      (.atom .no) ((Code.right K (A × (L ⊕ L)) L).use .yes))) ?_) ?_
  · simp only [Atom.time]; omega
  intro x; rcases e : v x with _|(_|_) <;> rfl

variable {m o : ℕ} {d : A → Data G L} {w : A → Axes T L}

def isHigh (p : Code K n d) (q : Code K m v) :
    Code K (n+m+80) (fun x => (track (d x)).high (v x)) := by
  refine Code.asFunction (Code.cap (Code.option (head q) (.atom (.flag false))
    ((Code.atom .init).binary ((p.last.fst L).atIdx ll (Code.right K A L)) .less)) ?_) ?_
  · simp only [Atom.time]; omega
  intro x; rcases e : v x with _|(_|_) <;> rfl

variable [DecidableEq G]

def link (p : Code K n d) (q : Code K m v) (r : Code K o w) :
    Code K (4*n+m+o+250) (fun x => (track (d x)).arrow (v x) (w x) : A → K) := by
  let left := Code.left K (A × L) L
  let i := left.last
  let j := Code.right K (A × L) L
  let group := (p.first.fst L).fst L
  let level := (p.last.fst L).fst L
  let same := (group.atIdx ll i).index gg (group.atIdx ll j)
  let next := ((level.atIdx ll i).use .cast).same (((level.atIdx ll j).use .inc).use .cast)
  refine Code.asFunction (Code.cap (Code.option (head q) (Code.zero K A)
    (Code.option ((finish r).fst L) (Code.zero K (A × L))
      (Code.branch (same.conj next) (Code.one K _) (Code.zero K _)))) ?_) ?_
  · simp only [Atom.time]; omega
  intro x
  rcases e : v x with a|(i|a) <;> rcases f : w x with b|(b|j) <;>
    simp only [headAt,endAt,f,Track.arrow,Track.follows,track,Bool.and_eq_true,decide_eq_true_eq,Int.natCast_inj]

abbrev Table (T G L K : Type) := Data G L × Matrix (Axes T L) (Axes T L) K

variable (K : Type) [Field K] [DecidableEq K]

def axis : Axis (Axes T L) := .sum tt (.sum ll ll)

def entry : Code K 1300 (fun x : (Table T G L K × Axes T L) × Axes T L =>
    (track x.1.1.1).wire x.1.1.2 x.1.2 x.2) := by
  let root := Code.input K ((Table T G L K × Axes T L) × Axes T L)
  let p := root.first.first.first
  let i := root.first.last
  let j := root.last
  let a := axis tt ll
  refine Code.cap (Code.branch (isHigh ll p i) (link gg ll p i j)
    (Code.branch (isHigh ll p j) ((link gg ll p j i).use .neg)
      (root.first.first.last.entry a a i j))) ?_
  simp only [Atom.time]; omega

def write : Code K (2000*(tt.len+2*ll.len+1)^2) (fun x : Table T G L K =>
    (track x.1).wire x.2) := by
  let a := axis tt ll
  refine Code.cap (.tab a (.tab a (entry tt gg ll K))) ?_
  dsimp only [a,axis,Axis.len,Axis.indices]
  simp only [List.length_append,List.length_map]
  ring_nf
  omega

end FastLDMI.Arms.Emit
