import GMP.Queries.Pool.Read
import GMP.Structures.Stream

/-!
# Loading and purging the live prefix

The receiver may contain auxiliary structures. Reading, changing it
and advancing through the prefix are paid for on the same execution.
-/

namespace GMP.Queries.Pool

open GMP.Cost GMP.Structures GMP.Structures.Mutations Keys.Index

variable {A S : Type} {M c : ℕ} {s x y : Multiset (Row A)} {v : Data A}
  {p : Handler (Row A) S} {R : S → Multiset (Row A) → Prop}
  {w : S} {b : Bool} {L : Multiset (Row A) → Prop}

def feedTo (blank : A) (p : Handler (Row A) S) (b : Bool)
    (z : Data A × S) : Run (Data A × S) :=
  stream (atPos blank) p (((z.1.1.1,b),z.1),z.2)

theorem feedTo_checked (u : Scalar Keys.Bit A) (blank : A) (k : Checked Keys.Bit p) (b : Bool) :
    Checked Keys.Bit (feedTo blank p b) := by
  certify_cost [stream_checked (.pair .index u) (at_checked u blank) k]

theorem Valid.feedTo (a : Valid M v s) (l : Legal M s) (blank : A) (h : Supports p L R c)
    (r : R w x) (lx : L x) (ly : L y) (op : Toggled b s x y) :
    let z := Pool.feedTo blank p b (v,w)
    z.1.1 = v ∧ R z.1.2 y ∧ z.2 ≤ 1+s.card*(4+c+3) := by
  have t : Toggled b (collect (Pool.atPos blank) v v.1.1) x y := by
    change Toggled b (Pool.list blank v) x y
    rwa [a.list l blank]
  have k := stream_spec h (fun i _ => (at_cost blank v i).le) r lx ly t
  rw [a.slots.card] at k
  unfold Pool.feedTo
  rw [a.slots.card]
  exact k

theorem Valid.install (a : Valid M v s) (l : Legal M s) (blank : A) (h : Supports p L R c)
    (r : R w 0) (lx : L s) :
    let z := Pool.feedTo blank p true (v,w)
    z.1.1 = v ∧ R z.1.2 s ∧ z.2 ≤ 1+s.card*(4+c+3) :=
  a.feedTo l blank h r (h.smaller (Multiset.zero_le _) lx) lx (by simp [Toggled])

theorem Valid.purge (a : Valid M v s) (l : Legal M s) (blank : A) (h : Supports p L R c)
    (r : R w s) (lx : L s) :
    let z := Pool.feedTo blank p false (v,w)
    z.1.1 = v ∧ R z.1.2 0 ∧ z.2 ≤ 1+s.card*(4+c+3) :=
  a.feedTo l blank h r lx (h.smaller (Multiset.zero_le _) lx) (by simp [Toggled])

end GMP.Queries.Pool
