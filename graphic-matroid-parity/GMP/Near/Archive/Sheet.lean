import GMP.Near.Codec.Scan
import GMP.Near.Codec.Publish
import GMP.Near.Fixed.Pipeline

/-!
# A single-coordinate input sheet

Both coordinates share the physical store, jump base and sampling
period. The owner count changes between the two partitions.
-/

namespace GMP.Near.Archive

open GMP.Cluster GMP.Cost GMP.Near.Fixed GMP.Near.Codec GMP.Near.Visit GMP.Near.Route

abbrev Config := (ℕ × ℕ × ℕ × ℕ × ℕ) × Store
abbrev Clip (k : ℕ) := ℕ × Payload k
abbrev Sheet (k : ℕ) := Array (Clip k)
abbrev Input (k : ℕ) := Config × ℕ × Sheet k

def Config.N (c : Config) := c.1.1
def Config.K (c : Config) := c.1.2.1
def Config.H (c : Config) := c.1.2.2.1
def Config.D (c : Config) := c.1.2.2.2.1
def Config.G (c : Config) := c.1.2.2.2.2
def Config.s (c : Config) := c.2

structure Setup (c : Config) : Prop where
  tree : Physical c.s c.N c.K c.H
  graph : Incidence c.s c.N
  base : 2 ≤ c.D
  fit : c.H ≤ c.D^36
  positive : 0 < c.G

def dummy (k : ℕ) : Clip k := (0,1,zeros k)

def get (k : ℕ) (z : Sheet k × ℕ) := z.1[z.2]?.getD (dummy k)

def clip {k : ℕ} (s : Input k) (i : ℕ) := get k (s.2.2,i)

structure ValidInput {k : ℕ} (s : Input k) : Prop where
  setup : Setup s.1
  clips : ∀ i < s.2.2.size, (clip s i).1 < s.2.1 ∧ ValidPayload s.1.N (clip s i).2

section Syntax
variable {F : Type}

theorem payloadScalar (k : ℕ) : Scalar F (Payload k) :=
  .pair .index (Tuple.scalar (.pair .index .index) k)

theorem clipScalar (k : ℕ) : Scalar F (Clip k) := .pair .index (payloadScalar _)

theorem rowScalar (k : ℕ) : Scalar F (Row k) := .pair .index (clipScalar _)

variable [Field F] [DecidableEq F]

def getFormula (k : ℕ) : Formula F (get k) :=
  Formula.read (clipScalar k) (.fst .arg) (.pure .index (.snd .arg)) (.lit (clipScalar k) _)

def rowValue (k : ℕ) (z : Near.Source k × ℕ) := row z.1 z.2

def rowFormula (k : ℕ) : Formula F (rowValue k) :=
  Formula.read (rowScalar k) (.snd (.snd (.fst .arg))) (.pure .index (.snd .arg))
    (.lit (rowScalar k) _)

end Syntax

variable {k m d i j : ℕ} {s : Input k}

theorem idiv (hi : i < m*d) (pos : 0 < d) : i/d < m :=
  (Nat.div_lt_iff_lt_mul pos).mpr hi

theorem imod (i : ℕ) (pos : 0 < d) : i%d < d := Nat.mod_lt i pos

theorem iadd (i d : ℕ) : i/d*d+i%d = i := by
  rw [Nat.mul_comm]
  exact Nat.div_add_mod ..

theorem get_at {t : Sheet k} {n : ℕ} {f : ℕ → Clip k} (a : Exact n f t) (hi : i < n) :
    get k (t,i) = f i := by
  simp only [get,a.cell i hi,Option.getD_some]

end GMP.Near.Archive
