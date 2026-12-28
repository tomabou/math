import GMP.Reduction.Array.Check

/-! # Two scalar writes on separately owned arrays -/

namespace GMP.Reduction.ArrayCode

open GMP.Cost

variable {E F X : Type} [Field F] [DecidableEq F]

abbrev Cells := Array ℕ × Array ℕ

/-- Save only the second index and value across the first cell edit. -/
theorem dualWrite {e : X → E} {a b : X → Array ℕ} {i j u v : X → ℕ}
    (m : Move F (fun x => (e x,a x,b x)))
    (hi : View F i) (hu : View F u) (hj : View F j) (hv : View F v) :
    Checked F (fun x => keep (e x)
      (Cost.bind (Cost.write (a x) (i x) (u x)) fun a' =>
       Cost.bind (Cost.write (b x) (j x) (v x)) fun b' => ret (a',b'))) := by
  have before : Move F (fun x => ((e x,b x),a x)) :=
    .comp m (.comp (.split .arg .swap) .unassoc)
  have first : Move F (fun x => (((e x,b x),j x,v x),a x)) :=
    .comp (.save (.pair .index .index) (.pair hj hv))
      (.comp (.split before .arg) swapLast)
  have one := Checked.update .index first hi hu
  have second : Move F (fun w : ((E × Array ℕ) × ℕ × ℕ) × Array ℕ =>
      ((w.1.1.1,w.2),w.1.1.2)) :=
    .comp (.split .fst .arg) swapLast
  have two := Checked.update .index second (.fst (.snd (.fst .arg))) (.snd (.snd (.fst .arg)))
  exact Checked.pipe one (Checked.pipe two (.value .assoc))

end GMP.Reduction.ArrayCode
