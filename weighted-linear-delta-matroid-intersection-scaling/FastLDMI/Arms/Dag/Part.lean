import FastLDMI.Arms.Dag.Op

/-! # Local instruction sequences of the comparison controller

Records are passed by reference. Constructing a tagged record writes
the tag and its individual payload words. Return writes charge the
result references. The same code is used for temporary columns.
-/
open Finset
namespace FastLDMI.Arms.Dag

inductive Part (I K : Type)
  | initial
  | endpoint (L A : Finset I) (x y : Symbol I K) (t : Finset I)
  | inner (L A : Finset I) (x : Symbol I K)
  | retire (L : Finset I) (k : I)
  | dual (A : Finset I) (x y : Symbol I K) (t : Finset I) (k : I)
  | emitPair
  | simple
  | check
  | sort
  | choice (A : Finset I) (φ : I → I) (k : I)
  | fuse (s t : Finset I)
  | recolor (φ : I → I) (w : Finset I) (k : I)
  | pairOut
  | keepOut
  | markTwo
  | empty
  | enter
  | done
  | cons

namespace Part
variable {I K : Type} [LinearOrder I] [Field K]

def ops : Part I K → List (Op I K)
  | .initial => [.full,.identity,.write,.write]
  -- Read M[j], its row and x's fields, form x', test reachability
  -- and scan for the last row. Both scans are eager.
  | .endpoint L A x y t => [.read,.read,.read,.read,.read,.block x t,
      .write,.write,.write,.active A (x.mask t),.seek L (x.mask t) y,.jump,.jump]
  | .inner L A x => [.read,.minus L A,.seek (L \ A) x x,.jump]
  | .retire L k => [.remove L k,.write]
  -- The division and field operations for the first source are
  -- followed by creating a mix node, tabulation, and reachability.
  | .dual A x y t k => [.read,.read,.div,.neg,.read,.read,.mul,.add,
      .read,.read,.write,.write,.write,.write,.write,
      .axpy (x.mask t) y k,.write,.write,.write,
      .active A ((x.mask t).diff y k),.jump]
  | .emitPair => [.read,.read,.read,.read,.neg,
      .write,.write,.write,.write,.write,.write,.write]
  -- M[k].e, a say node, a lift node, and a return.
  | .simple => [.read,.read,.write,.write,.write,.write,.write,.write,.write]
  -- Two mask tests and membership branches plus the index and
  -- scalar equality tests and their branches.
  | .check => [.read,.jump,.read,.jump,.read,.compare,.jump,.read,.compare,.jump]
  | .sort => [.read,.read,.compare,.jump]
  | .choice A φ k => [.read,.group A φ (φ k),.read]
  | .fuse s t => [.unite s t,.write]
  | .recolor φ w k => [.merge φ w k,.write]
  -- Return from two children: lift, add, lift and fork.
  | .pairOut => [.read,.read,.read,.read,.read,
      .write,.write,.write,.write,.write,.write,.write,
      .write,.write,.write,.write,.write,.write,.write]
  | .keepOut => [.read,.read,.write,.write,.write,.write,.write,.write]
  | .markTwo => [.read,.read,.read,.read,
      .write,.write,.write,.write,.write,.write,.write,.write]
  | .empty => [.empty]
  | .enter => [.read,.read,.read,.read,.write,.jump]
  | .done => [.jump,.write,.write,.write,.write]
  | .cons => [.read,.read,.write,.write,.write]

theorem len (p : Part I K) : p.ops.length ≤ 24 := by
  cases p <;> simp only [ops,List.length_cons,List.length_nil] <;> decide

end Part

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K] [DecidableEq K]

def charge (d : Order I) (s : List (Part I K)) := bill d (s.flatMap Part.ops)

abbrev fee (d : Order I) := rate d * 240

theorem charge_le (d : Order I) (s : List (Part I K)) (m : s.length ≤ 10) :
    charge d s ≤ fee d := by
  have q : (s.flatMap Part.ops).length ≤ s.length * 24 := by
    clear m
    induction s with
    | nil => simp
    | cons a l ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_cons]
      have y := a.len;omega
  exact (bill_bound _ _).trans (Nat.mul_le_mul_left _ (by omega))

end FastLDMI.Arms.Dag
