import WLMI.ThreadBits.Levels

/-! # Erased handles used by the two kinds of recursive call -/
noncomputable section
namespace WLMI.ThreadBits.Shape
open Twin (vec same pair sum Link)
open WLMI.Flag WLMI.Skin
variable {K : Type} [Field K] [DecidableEq K] (C : Machine K)

abbrev price (n : ℕ) : Link (Price n) (Price n) := vec (Color (Fin n)) same
abbrev notes (n : ℕ) := pair (price n) (pair (price n) (price n))
abbrev colors (n : ℕ) : Link (Colors n) (Colors n) := vec (Fin n) same
abbrev memo (n : ℕ) : Link (Memo n) (Memo n) := pair (colors n) (notes n)
abbrev wt (n : ℕ) : Link (Wt n) (Wt n) := vec (Fin n) same
abbrev fit (n : ℕ) : Link (Fit n) (Fit n) := pair (price n) same
abbrev target (n : ℕ) : Link (Target n) (Target n) := pair same (fit n)
abbrev letters (l : ℕ) : Link (Alphabet K l) (Alphabet K l) := vec (Fin l) C.link
abbrev pack (n r : ℕ) : Link (Pack K n r) (Pack K n r) :=
  pair (vec (Fin n) (vec (Fin r) C.link))
    (pair (vec (Fin r) (vec (Fin n) C.link)) (vec (Fin n) C.link))
abbrev family (n : ℕ) : Link (Family K n) (Family K n) :=
  vec (Fin n) (vec (Color (Fin n)) C.link)
abbrev detail (n : ℕ) := pair (wt n) (pair (colors n) (same (A:=ℝ)))
abbrev request (n r l : ℕ) : Link (Split.Request K n r l) (Split.Request K n r l) :=
  pair (letters C l) (pair (pack C n r) (wt n))

abbrev wIn (n r l : ℕ) := pair (letters C l) (pair (pack C n r) (detail n))
abbrev dIn (n l : ℕ) := pair (letters C l) (pair (family C n) (detail n))
abbrev wOut (n r : ℕ) := pair (pack C n r) (notes n)
abbrev dOut (n : ℕ) := pair (family C n) (notes n)
abbrev wRound (n r l : ℕ) := pair (wIn C n r l) (price n)
abbrev dRound (n l : ℕ) := pair (dIn C n l) (price n)
abbrev wOpened (n r : ℕ) := pair (same (A:=ℝ)) (wOut C n r)
abbrev dOpened (n : ℕ) := pair (same (A:=ℝ)) (dOut C n)
abbrev wNew (n r l : ℕ) := pair (wRound C n r l) (wOpened C n r)
abbrev dNew (n l : ℕ) := pair (dRound C n l) (dOpened C n)
abbrev wPending (n r l : ℕ) := pair (wNew C n r l) (target n)
abbrev dPending (n l : ℕ) := pair (dNew C n l) (target n)
abbrev life (n : ℕ) := pair (colors n) (pair (same (A:=ℝ)) (same (A:=ℝ)))
abbrev kept (n r l : ℕ) := pair (letters C l) (pair (wOut C n r) (life n))
abbrev wBoth (n r l : ℕ) := pair (kept C n r l) (kept C n r l)
abbrev dLife (n : ℕ) := pair (dOut C n) (life n)
abbrev dBoth (n : ℕ) := pair (dLife C n) (dLife C n)
abbrev wEnd (n r l : ℕ) := sum (pair (wRound C n r l) (wBoth C n r l)) (memo n)
abbrev dEnd (n l : ℕ) := sum (pair (dRound C n l) (dBoth C n)) (memo n)

end WLMI.ThreadBits.Shape
