import GMP.Near.Bins.Mask

/-!
# Access to the current live rows and their colors

These scalar lookups are common to all copies of the same
registration. A stable reference survives deletion of the
position from which it originated.
-/

namespace GMP.Near.Bins

open GMP.Cost GMP.Queries.Digit GMP.Near.Fixed

abbrev Store (E : Type) := (Epoch × Mask) × E

structure Snapshot (E : Type) where
  valid : E → Prop
  bank : E → ℕ
  active : ℕ → Prop
  color : ℕ → ℕ
  references : ℕ
  key : ℕ → ℕ

structure Access (E : Type) where
  palette : Prefix.Palette E
  alive : E × ℕ → Run Bool
  check : Expr Bit alive

variable {E : Type}

structure Honors (x : Epoch) (S : Snapshot E) (a : Access E) : Prop where
  active : ∀ e, S.valid e → ∀ i, i < length x.1 →
    ((a.alive (e,row (file x.1) i)).1 = true ↔ S.active (row (file x.1) i))
  color : ∀ e, S.valid e → ∀ i, i < length x.1 →
    (a.palette.row.read (e,row (file x.1) i+1)).1 = S.color (row (file x.1) i)
  key : ∀ e, S.valid e → ∀ j, 0 < j → j ≤ S.references →
    (a.palette.ref.read (e,j)).1 = S.key j

def raw (z : Depot) (j : ℕ) := row (file z) (atom z j)
def openAt (x : Epoch) (j : ℕ) := j < length x.1 → ¬Marked x (atom x.1 j)

def pool (x : Epoch) (S : Snapshot E) : Prefix.World (Store E) where
  count := 2*length x.1
  member j i := raw x.1 j = i ∧ openAt x j ∧ S.active i
  color := S.color
  valid z := z.1.1 = x ∧ ExactMask x z.1.2 ∧ S.valid z.2
  bank z := S.bank z.2

def names (a : Access E) : Prefix.Palette (Store E) := a.palette.input (.snd .arg)

def alive (a : Access E) (v : E × ℕ) := (a.alive v).1

def read (a : Access E) (v : Store E × ℕ) :=
  let z := v.1.1.1.1
  let j := v.2
  let i := atom z j
  let r := row (file z) i
  if decide (j < length z) && flag v.1.1.2 i then 0
  else if alive a (v.1.2,r) then r+1 else 0

def aliveFormula (a : Access E) : Formula Bit (alive a) := Formula.lift a.check

def readFormula (a : Access E) : Formula Bit (read a) := by fixed_formula [aliveFormula a]

def reader (a : Access E) : Prefix.Reader (Store E) :=
  ⟨(readFormula a).run,(readFormula a).check⟩

variable {z : Depot} {x : Epoch} {j i : ℕ} {a : Access E} {S : Snapshot E}

theorem Stock.atom (h : Stock z) (hj : j < 2*length z) :
    Bins.atom z j < length z := by
  rw [Bins.atom]
  split
  next lt => exact h.grouped.perm.valid _ lt
  omega

theorem Honors.names (h : Honors x S a) (g : Correct x) :
    Prefix.Colors (Bins.names a) (pool x S) S.references S.key := by
  constructor
  · intro e he i m
    obtain ⟨j,lt,eq,_,_⟩ := m
    subst i
    exact h.color _ he.2.2 _ (g.1.atom lt)
  exact fun e he => h.key _ he.2.2

theorem Honors.read (h : Honors x S a) (g : Correct x)
    {m : Mask} (hm : ExactMask x m) {e : E} (he : S.valid e)
    (j : ℕ) (lt : j < 2*length x.1) (i : ℕ) :
    (pool x S).member j i ↔ Bins.read a (((x,m),e),j) = i+1 := by
  have valid := g.1.atom lt
  have gate := h.active e he _ valid
  have mask := hm.2 _ valid
  simp only [pool,raw,openAt,Bins.read,Bool.and_eq_true,decide_eq_true_eq,
    mask,alive,gate]
  split_ifs <;> simp_all
  all_goals intro eq; rw [← eq]; exact gate

theorem Honors.singles (h : Honors x S a) (g : Correct x) :
    Prefix.Singles (reader a) (pool x S) := by
  intro e valid j lt i
  obtain ⟨⟨y,m⟩,e⟩ := e
  change y = x ∧ ExactMask x m ∧ S.valid e at valid
  obtain ⟨rfl,hm,ok⟩ := valid
  rw [reader,(readFormula a).value]
  exact h.read g hm ok _ lt _

end GMP.Near.Bins
