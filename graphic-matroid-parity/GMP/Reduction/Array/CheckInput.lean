import GMP.Reduction.Array.Input

/-! # Scalar syntax of four endpoint accesses and a stable sort digit -/

namespace GMP.Reduction.ArrayCode

open GMP.Cost

variable {F : Type} [Field F] [DecidableEq F]

omit [Field F] [DecidableEq F] in
theorem scalarEdge : Scalar F Edge := .pair .index .index
omit [Field F] [DecidableEq F] in
theorem scalarPair : Scalar F Pair := .pair scalarEdge scalarEdge

theorem exprEdgeAt : Expr F (fun z : Array ℕ × ℕ => edgeAt z.1 z.2) := by
  unfold edgeAt
  apply letExpr
  · exact .read .index (.fst .arg) (.snd .arg) (.lit .index 0)
  apply letExpr
  · exact .idx .add (.snd (.fst .arg)) (.lit .index 1)
  apply letExpr
  · exact .read .index (.fst (.fst (.fst .arg))) (.snd .arg) (.lit .index 0)
  exact .value scalarEdge (.pair (.snd (.fst (.fst .arg))) (.snd .arg))

theorem exprPair : Expr F (fun z : Array ℕ × ℕ => readPair z.1 z.2) := by
  unfold readPair
  apply letExpr
  · exact .idx .mul (.lit .index 4) (.snd .arg)
  apply letExpr
  · exact .input (.pair (.fst (.fst .arg)) (.snd .arg)) exprEdgeAt
  apply letExpr
  · exact .idx .add (.snd (.fst .arg)) (.lit .index 2)
  apply letExpr
  · exact .input (.pair (.fst (.fst (.fst (.fst .arg)))) (.snd .arg)) exprEdgeAt
  exact .value scalarPair (.pair (.snd (.fst (.fst .arg))) (.snd .arg))

theorem exprOriented : Expr F oriented :=
  .branch (.idx .le (.fst .arg) (.snd .arg)) (.value scalarEdge .arg)
    (.value scalarEdge (.pair (.snd .arg) (.fst .arg)))

theorem exprInOrder : Expr F (fun z : Pair => inOrder z.1 z.2) :=
  .branch (.idx .eq (.fst (.fst .arg)) (.fst (.snd .arg)))
    (.idx .le (.snd (.fst .arg)) (.snd (.snd .arg)))
    (.idx .lt (.fst (.fst .arg)) (.fst (.snd .arg)))

theorem exprOrdered : Expr F ordered := by
  unfold ordered
  apply letExpr
  · exact .input (.fst .arg) exprOriented
  apply letExpr
  · exact .input (.snd (.fst .arg)) exprOriented
  exact .branch (.input (.pair (.snd (.fst .arg)) (.snd .arg)) exprInOrder)
    (.value scalarPair (.pair (.snd (.fst .arg)) (.snd .arg)))
    (.value scalarPair (.pair (.snd .arg) (.snd (.fst .arg))))

theorem exprKey : Expr F (fun z : Array ℕ × ℕ => readKey z.1 z.2) :=
  letExpr (q := fun _ => ordered) exprPair (.input (.snd .arg) exprOrdered)

theorem exprDigit {proj : Pair → ℕ} (h : View F proj) : ReadDigit F (digit proj) :=
  letExpr (q := fun _ t => ret (proj t)) exprKey (.value .index (.comp (.snd .arg) h))

end GMP.Reduction.ArrayCode
