import GMP.Near.Short.Menu
import GMP.Near.Aggregate
import GMP.Tour.Parity

/-!
# The two roles of a numerical copy

For a fixed query the user supplies the two indices for the two
possible raw bits. Small lists compute this bit from the four
original ranks. Ordinary lists obtain it from the partition.
-/

namespace GMP.Near.Short

open GMP.Near.Bins GMP.Near.Aggregate GMP.Queries.Digit

abbrev Columns := Radix.Key × Radix.Key

def four (r : Radix.Key) := [r.1,r.2.1,r.2.2.1,r.2.2.2]
def eight (c : Columns) := four c.1 ++ four c.2

def raw (rev : Bool) (r : Radix.Key) (c : Columns) : Bit :=
  Tour.query rev id (four r) (eight c)

def rawBit (rev : Bool) (r : Radix.Key) (c : Columns) :=
  decide (raw rev r c = 1)

def Menu.choose (U : Menu) (c : Choice) (rev : Bool) (cols : Columns)
    (i : ℕ) (r : Radix.Key) :=
  U.positive (copy c (rawBit rev r cols)) i r

variable {E : Type} {k : ℕ}

abbrev Tokens := Array Radix.Key

def pos (x : Tokens) (i : ℕ) := x[i]?.getD (0,0,0,0)

structure Matches (f : Bool) (s : Source k) (q : Near.Row k) (x : Tokens)
    (U : Menu) (S : Snapshot E) (c : Choice) (P : ℕ → Prop) : Prop where
  valid : ∀ b, copy c b < U.copies
  ref : c.2 ≤ S.references
  test : ∀ b i, i < s.2.2.size → (Near.row s i).1 = q.1 →
    alpha f s.2.1 (Near.row s i) q = Cluster.flag (b = true) → available S c.2 i →
    (U.positive (copy c b) i (pos x i) ↔ P i)

variable {f rev : Bool} {s : Source k} {q : Near.Row k} {x : Tokens}
    {U : Menu} {S : Snapshot E} {c : Choice} {P : ℕ → Prop}
    {z : Depot} {d : Cuts} {y : Feed} {cols : Columns}

theorem Ordered.sees (h : Ordered U z d) (records : Records y (file z)) (l u i) :
    h.rule.Chosen l u i ↔ member y.1.1 u i ∧ U.positive l i (pos y.1.2 i) := by
  apply records.chosen
  intro j hj
  change accepted U z l j ↔ _
  rw [accepted,Bins.row,records.value j hj]
  rfl

theorem Matches.decision (h : Matches f s q y.1.2 U S c P)
    (data : Ordered U z d) (records : Records y (file z)) :
    Decision f s q y.1.1 data.rule S c P := by
  refine ⟨h.valid,h.ref,?_⟩
  intro b i lt rect eq live u member
  rw [data.sees records, and_iff_right member]
  exact h.test b i lt rect eq live

structure Exact (f : Bool) (s : Source k) (q : Near.Row k) (x : Tokens)
    (rev : Bool) (cols : Columns) : Prop where
  bit : ∀ i < s.2.2.size, (Near.row s i).1 = q.1 →
    alpha f s.2.1 (Near.row s i) q = Cluster.flag (rawBit rev (pos x i) cols = true)

theorem Matches.small (h : Matches f s q x U S c P)
    (tour : Exact f s q x rev cols) (i) (lt : i < s.2.2.size)
    (rect : (Near.row s i).1 = q.1) (ok : available S c.2 i) :
    U.choose c rev cols i (pos x i) ↔ P i :=
  h.test _ i lt rect (tour.bit _ lt rect) ok

end GMP.Near.Short
