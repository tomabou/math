import GMP.Time.Search.Rim

/-!
# Side regions of a history chain

Only the two end regions are named. The union of their candidate
lists has fixed size ten. In particular a chain can cross many
cluster depths without increasing the size of its selector table.
-/

namespace GMP.Search.Geometry

open GMP.Cost GMP.Shell GMP.Cluster GMP.Queries.Digit GMP.Reduction.ArrayCode

abbrev Chain := Shape × Shape

def difference (s : Store) (p : Chain) := minus (region s p.1) (region s p.2)

def gap (s : Store) (p : Chain) := without (punctured s p.1) (punctured s p.2)

def outline (s : Store) (p : Chain) : Run (Names 10) :=
  Cost.bind (margin s p.1) fun a =>
  Cost.bind (margin s p.2) fun b =>
  ret (append 5 5 a b)

section Syntax

variable {F : Type} [Field F] [DecidableEq F]

theorem exprGap : Reads F (fun z : Store × Chain => gap z.1 z.2) :=
  exprWithout (E := Store × Chain)
    (q := fun z => punctured z.1 z.2.1) (w := fun z => punctured z.1 z.2.2)
    (Expr.input (.pair (.pair (.fst (.fst .arg)) (.fst (.snd (.fst .arg)))) (.snd .arg))
      exprPunctured)
    (Expr.input (.pair (.pair (.fst (.fst .arg)) (.snd (.snd (.fst .arg)))) (.snd .arg))
      exprPunctured)

theorem exprOutline : Expr F (fun z : Store × Chain => outline z.1 z.2) := by
  unfold outline
  apply letExpr
  · exact .input (.pair (.fst .arg) (.fst (.snd .arg))) exprMargin
  apply letExpr
  · exact .input (.pair (.fst (.fst .arg)) (.snd (.snd (.fst .arg)))) exprMargin
  exact .value (Tuple.scalar .index 10)
    (.comp (.pair (.snd (.fst .arg)) (.snd .arg)) (viewAppend 5 5))

end Syntax

def Bounded (K : ℕ) (p : Shape) := p.1 ≤ K ∧ p.2 ≤ K

variable {s : Store} {N K H : ℕ} {p r : Shape}

theorem outline_cost (s : Store) (p : Chain) : (outline s p).2 = 14 := rfl

theorem gap_spec (s : Store) (N : ℕ) (p : Chain) :
    ReadsRegion N 43 (difference s p) (gap s p) :=
  without_spec (punctured_spec _ _ _) (punctured_spec _ _ _)

theorem Bounded.anchor (b : Bounded K p) (l : Layout s N K H) :
    Anchor s N (region s p) 5 (margin s p).1 := Geometry.anchor l b.1 b.2

theorem outline_cover (l : Layout s N K H) (b : Bounded K p) (d : Bounded K r) :
    Covers s N (difference s (p,r)) 10 (outline s (p,r)).1 :=
  covers_minus (b.anchor l).1 (d.anchor l).1

end GMP.Search.Geometry
