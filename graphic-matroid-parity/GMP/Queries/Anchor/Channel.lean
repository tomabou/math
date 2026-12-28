import GMP.Queries.Anchor.Tree
import GMP.Queries.Net.Answer

/-!
# Restricting a comparison grid to a channel

The same comparison is applied to every edge on a walk. Exclusion
by color uses different channels. The predicate off channel is zero.
-/

namespace GMP.Queries.Anchor

open GMP.Cost
open Keys (Bit Choice Realizes)

variable {A X Y : Type} {D : Choice X Y} {p : ℕ → X → Y → Bit}

def matchId : Choice ℕ ℕ := ⟨Keys.equal,Keys.less.or Keys.less.flip⟩

def identifyId (h i j : ℕ) : Bit := if Keys.cut h i = Keys.cut h j then 1 else 0

theorem realizesId : Realizes matchId identifyId := by
  refine ⟨Keys.equal_small,Keys.less_small.or Keys.less_small.flip .index .index,?_,?_⟩
  · intro h x y
    simp [matchId,identifyId]
  · intro h x y
    simp [matchId,identifyId,Keys.Test.hit_or,Keys.Test.hit_flip]

def gate (D : Choice X Y) : Choice (ℕ × X) (ℕ × Y) :=
  let a := matchId.pre Prod.fst Prod.fst
  let b := D.pre Prod.snd Prod.snd
  ⟨a.nz.and b.nz,a.zero.or b.zero⟩

def selected (p : ℕ → X → Y → Bit) (h : ℕ) (x : ℕ × X) (y : ℕ × Y) :=
  if Keys.cut h x.1 = Keys.cut h y.1 then p h x.2 y.2 else 0

theorem gate_realizes (a : Realizes D p) (l : Scalar Bit X) (r : Scalar Bit Y) :
    Realizes (gate D) (selected p) := by
  have sc := Scalar.pair (.index (F := Bit)) l
  have sd := Scalar.pair (.index (F := Bit)) r
  have i := realizesId.pre .index .index (.fst .arg) (.fst .arg) (V := ℕ × X) (W := ℕ × Y)
  have j := a.pre l r (.snd .arg) (.snd .arg) (V := ℕ × X) (W := ℕ × Y)
  refine ⟨i.left.and j.left sc sd,i.right.or j.right sc sd,?_,?_⟩
  · intro h x y
    rw [gate,Keys.Test.hit_and,i.nonzero,j.nonzero]
    by_cases e : Keys.cut h x.1 = Keys.cut h y.1 <;> simp [selected,identifyId,e]
  · intro h x y
    rw [gate,Keys.Test.hit_or,i.vanish,j.vanish]
    by_cases e : Keys.cut h x.1 = Keys.cut h y.1 <;> simp [selected,identifyId,e]

abbrev Request (b : ℕ) := ℕ × Tuple b

def test (a b : ℕ) : Choice ((ℕ × A) × Tuple a) (Request b) :=
  (gate (Keys.grid a b)).pre (fun x => (x.1.1,x.2)) id

def score (a b : ℕ) (h : ℕ) (x : (ℕ × A) × Tuple a) (y : Request b) :=
  selected (Keys.value a b) h (x.1.1,x.2) y

theorem score_realizes (a b : ℕ) : Realizes (test (A := A) a b) (score a b) := by
  exact (gate_realizes (Keys.grid_realizes a b) (tuple a) (tuple b)).pre
    (.pair .index (tuple a)) (.pair .index (tuple b)) (.pair (.fst (.fst .arg)) (.snd .arg)) .arg

theorem score_eq {a b h : ℕ} {x : (ℕ × A) × Tuple a} {y : Request b}
    (cx : x.1.1 < 2^h) (cy : y.1 < 2^h) (hx : Within a x.2 (2^h)) (hy : Within b y.2 (2^h)) :
    score a b h x y = if x.1.1 = y.1 then
      Tour.query false id (tokens a x.2) (tokens b y.2) else 0 := by
  unfold score selected
  rw [Keys.cut_exact cx,Keys.cut_exact cy,Keys.grid_value a b h _ _ hx hy]
  rfl

end GMP.Queries.Anchor
