import GMP.Time.Search.AtlasReach
import GMP.Time.Search.Catalog

/-!
# Constant-size second-coordinate selectors and their transfers
-/

namespace GMP.Search.Atlas

open GMP.Cluster hiding Shape
open GMP.Cost GMP.Queries.Digit GMP.Search.Geometry

variable {s : GMP.Cluster.Store} {p : Tree} {K N H i j e : ℕ}

open GMP.Shell GMP.Reduction.ArrayCode

abbrev Edge := Store × Shape
abbrev Span := Store × Chain

def tag (z : Edge × ℕ) : Run ℕ :=
  Cost.bind (margin z.1.1 z.1.2) fun u =>
  signature z.1.1 z.2 5 u

def roll (z : (Edge × Shape) × ℕ) : Run ℕ :=
  Cost.bind (margin z.1.1.1 z.1.1.2) fun t =>
  Cost.bind (margin z.1.1.1 z.1.2) fun u =>
  climb z.1.1.1 (punctured z.1.1.1 z.1.1.2) 5 t z.2 5 u

def spot (z : Edge × Ink) : Run ℕ :=
  Cost.bind (margin z.1.1 z.1.2) fun t =>
  Geometry.encode z.1.1 (punctured z.1.1 z.1.2) (paint z.1.1 z.2) 5 t

def beam (z : Span × Ink) : Run ℕ :=
  Cost.bind (outline z.1.1 z.1.2) fun t =>
  Geometry.encode z.1.1 (gap z.1.1 z.1.2) (paint z.1.1 z.2) 10 t

def slice (z : (Edge × Chain) × ℕ) : Run ℕ :=
  Cost.bind (margin z.1.1.1 z.1.1.2) fun t =>
  Cost.bind (outline z.1.1.1 z.1.2) fun u =>
  narrow z.1.1.1 10 u z.2 (punctured z.1.1.1 z.1.1.2) 5 t

def bisect (z : (Span × Chain) × ℕ) : Run ℕ :=
  Cost.bind (outline z.1.1.1 z.1.1.2) fun t =>
  Cost.bind (outline z.1.1.1 z.1.2) fun u =>
  narrow z.1.1.1 10 u z.2 (gap z.1.1.1 z.1.1.2) 10 t

theorem tag_expr : Expr Bit tag := by
  unfold tag
  apply letExpr
  · exact .input (.fst .arg) exprMargin
  exact .input (.pair (.pair (.fst (.fst (.fst .arg))) (.snd (.fst .arg))) (.snd .arg))
    (exprSignature 5)

theorem roll_expr : Expr Bit roll := by
  unfold roll
  apply letExpr
  · exact .input (.fst (.fst .arg)) exprMargin
  apply letExpr
  · exact .input (.pair (.fst (.fst (.fst (.fst .arg)))) (.snd (.fst (.fst .arg)))) exprMargin
  exact .input (.pair (.pair (.fst (.fst (.fst (.fst .arg))))
    (.pair (.snd (.fst .arg)) (.snd (.fst (.fst .arg))))) (.snd .arg))
    (exprClimb (E := Edge) (.fst .arg) exprPunctured 5 5)

theorem spot_expr : Expr Bit spot := by
  unfold spot
  apply letExpr
  · exact .input (.fst .arg) exprMargin
  exact exprEncode (E := Edge × Ink) (.fst (.fst .arg))
    (exprPunctured.focus (.fst .arg))
    (exprPaint.focus (.pair (.fst (.fst .arg)) (.snd .arg))) 5

theorem beam_expr : Expr Bit beam := by
  unfold beam
  apply letExpr
  · exact .input (.fst .arg) exprOutline
  exact exprEncode (E := Span × Ink) (.fst (.fst .arg))
    (exprGap.focus (.fst .arg))
    (exprPaint.focus (.pair (.fst (.fst .arg)) (.snd .arg))) 10

theorem slice_expr : Expr Bit slice := by
  unfold slice
  apply letExpr
  · exact .input (.fst (.fst .arg)) exprMargin
  apply letExpr
  · exact .input (.pair (.fst (.fst (.fst (.fst .arg)))) (.snd (.fst (.fst .arg)))) exprOutline
  exact .input (.pair (.pair (.fst (.fst (.fst (.fst .arg))))
    (.pair (.snd .arg) (.snd (.fst (.fst .arg))))) (.snd (.fst .arg)))
    (exprNarrow (E := Edge) (.fst .arg) exprPunctured 10 5)

theorem bisect_expr : Expr Bit bisect := by
  unfold bisect
  apply letExpr
  · exact .input (.fst (.fst .arg)) exprOutline
  apply letExpr
  · exact .input (.pair (.fst (.fst (.fst (.fst .arg)))) (.snd (.fst (.fst .arg)))) exprOutline
  exact .input (.pair (.pair (.fst (.fst (.fst (.fst .arg))))
    (.pair (.snd .arg) (.snd (.fst (.fst .arg))))) (.snd (.fst .arg)))
    (exprNarrow (E := Span) (.fst .arg) exprGap 10 10)

end GMP.Search.Atlas

