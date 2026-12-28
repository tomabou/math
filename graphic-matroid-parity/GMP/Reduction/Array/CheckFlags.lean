import GMP.Reduction.Array.Flags

/-! # Syntax of the stable head and pair-usability tests -/

namespace GMP.Reduction.ArrayCode

open GMP.Cost

variable {F : Type} [Field F] [DecidableEq F]

theorem exprSameEdge : Expr F (fun z : Pair => sameEdge z.1 z.2) := by
  unfold sameEdge
  apply letExpr
  · exact .idx .eq (.fst (.fst .arg)) (.fst (.snd .arg))
  apply letExpr
  · exact .idx .eq (.snd (.fst (.fst .arg))) (.snd (.snd (.fst .arg)))
  exact .conj (.snd (.fst .arg)) (.snd .arg)

theorem exprSamePair : Expr F (fun z : Pair × Pair => samePair z.1 z.2) := by
  unfold samePair
  apply letExpr
  · exact .input (.pair (.fst (.fst .arg)) (.fst (.snd .arg))) exprSameEdge
  apply letExpr
  · exact .input (.pair (.snd (.fst (.fst .arg))) (.snd (.snd (.fst .arg)))) exprSameEdge
  exact .conj (.snd (.fst .arg)) (.snd .arg)

theorem exprUsable : Expr F usable := by
  unfold usable
  apply letExpr
  · exact .idx .eq (.fst (.fst .arg)) (.snd (.fst .arg))
  apply letExpr
  · exact .idx .eq (.fst (.snd (.fst .arg))) (.snd (.snd (.fst .arg)))
  apply letExpr
  · exact .input (.fst (.fst .arg)) exprSameEdge
  apply letExpr
  · exact .disj (.snd (.fst (.fst .arg))) (.snd (.fst .arg))
  apply letExpr
  · exact .disj (.snd .arg) (.snd (.fst .arg))
  exact .neg (.snd .arg)

theorem exprFirst : Expr F (fun z : ℕ × Pair × Pair => first z.1 z.2.1 z.2.2) := by
  unfold first
  apply letExpr
  · exact .input (.snd .arg) exprSamePair
  apply letExpr
  · exact .neg (.snd .arg)
  apply letExpr
  · exact .idx .eq (.fst (.fst (.fst .arg))) (.lit .index 0)
  exact .disj (.snd .arg) (.snd (.fst .arg))

theorem exprLookup : Expr F (fun z : Cells × ℕ => lookup z.1.1 z.1.2 z.2) := by
  unfold lookup
  apply letExpr
  · exact .read .index (.snd (.fst .arg)) (.snd .arg) (.lit .index 0)
  exact .input (.pair (.fst (.fst (.fst .arg))) (.snd .arg)) exprKey

theorem exprSurvivor :
    ReadFlag F (fun z : Cells => survivor z.1 z.2) := by
  unfold ReadFlag survivor
  apply letExpr
  · exact exprLookup
  apply letExpr
  · exact .idx .sub (.snd (.fst .arg)) (.lit .index 1)
  apply letExpr
  · exact .input (.pair (.fst (.fst (.fst .arg))) (.snd .arg)) exprLookup
  apply letExpr
  · exact .input (.pair (.snd (.fst (.fst (.fst .arg))))
      (.pair (.snd .arg) (.snd (.fst (.fst .arg))))) exprFirst
  apply letExpr
  · exact .input (.snd (.fst (.fst (.fst .arg)))) exprUsable
  exact .conj (.snd .arg) (.snd (.fst .arg))

end GMP.Reduction.ArrayCode
