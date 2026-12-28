import GMP.Four.Between
import GMP.Four.Split
import GMP.Four.Color

/-!
# Physical data for the four-endpoint lemma

U indexes the nonzero tree representations under consideration.
Through level k they are exactly the live ordinary tree rows.
Y indexes the live ordinary nontree rows. Each high position that
can be used in a repair is supplied with its shell's true color.
The anchor is relevant only to a difference of two units.
-/

namespace GMP.Four

variable {V E U Y C : Type} {x z r s t : E} {u v w : V} {Q : V → Prop}
  {A B D : U} {y j : Y} {p p' : Pattern} {i d k h : ℕ} {c : C} {b : Option C}

structure Scene (V E U Y C : Type) where
  k : ℕ
  T : Tree V E
  low : Palette Y C
  cuts : Palette U C
  row : Y → Quad V
  rep : U → Support E
  base : U → ℕ

namespace Scene

variable (m : Scene V E U Y C)

def length := 2*m.k+1
def value (A : U) := (m.rep A).bit m.T
def reads (x : E) (y : Y) := (m.row y).Touch (m.T.side x)
def lookup (i : ℕ) (x : E) (y : Y) := m.low.level y = i ∧ m.reads x y
def contacts (y : Y) (i : ℕ) (j : Bool) (A : U) :=
  m.cuts.level A = i ∧ (m.row y).hit j (m.value A)

/-- Free through level i−1, with i = 0 allowed. -/
structure Free (i : ℕ) (x : E) : Prop where
  unused : ∀ A, m.cuts.level A < i → x ∉ m.rep A
  missed : ∀ y, m.low.level y < i → ¬ m.reads x y

def Same (i : ℕ) (b : Option C) (u v : V) :=
  ∀ A, m.cuts.level A < i → allow b (m.cuts.color A) → m.value A u = m.value A v

def parts (i : ℕ) (b : Option C) (x z : E) := m.Same i b (m.T.loc x) (m.T.loc z)

def delta (d : ℕ) (x z : E) (A : U) :=
  m.cuts.level A = d ∧ Path (m.value A) (m.T.loc x) (m.T.loc z)

structure First (d : ℕ) (x z : E) : Prop where
  prior : m.parts d none x z
  apart : Has (m.delta d x z)

def group (d : ℕ) (y : Y) (A : U) :=
  m.cuts.level A = d ∧ Varies (m.value A) (m.row y).region

def Quiet (Q : V → Prop) (d : ℕ) :=
  ∀ A, m.cuts.level A < d → ¬ Varies (m.value A) Q

structure Early (y : Y) (d : ℕ) (p : Pattern) : Prop where
  prior : m.Quiet (m.row y).region d
  chosen : ∃ A, m.cuts.level A = d ∧ (m.row y).Split (m.value A) p

structure PairRow (y : Y) (a : ℕ) : Prop where
  below : a < m.low.level y
  before : ∀ A, m.cuts.level A < a → ∀ j, ¬ (m.row y).hit j (m.value A)
  heads : Heads m.cuts a (m.contacts y a false) (m.contacts y a true) (m.low.color y)

def Trivial (y : Y) := ∃ j, (m.row y).start j = (m.row y).stop j

/-- The conditions needed at a single date. -/
structure Sound : Prop where
  range : ∀ y, m.low.level y ≤ m.k
  valid : ∀ A, (m.rep A).Valid
  disjoint : ∀ {A B}, m.cuts.color A ≠ m.cuts.color B → (m.rep A).Disjoint (m.rep B)
  price : ∀ {A y}, m.cuts.level A + m.low.level y < m.length →
    m.cuts.color A ≠ m.low.color y → ¬ (m.row y).Touch (m.value A)
  row : ∀ y, m.Trivial y ∨ ∃ a, m.PairRow y a
  lower : ∀ {A x z}, (m.rep A).Duo x z → m.base A < m.cuts.level A
  parity : ∀ {A x z}, (m.rep A).Duo x z → ∀ B, m.cuts.level B ≠ m.base A
  free : ∀ {A x z}, (m.rep A).Duo x z → m.Free (m.base A) x
  heads : ∀ {A x z}, (m.rep A).Duo x z →
    Heads m.low (m.base A) (m.lookup (m.base A) x) (m.lookup (m.base A) z) (m.cuts.color A)

end Scene
end GMP.Four
