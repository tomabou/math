import NR53.Peek
import NR53.History

/-! Scalar charge for finding a pivot, including all reads of the
current unit mask. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ordinary.Greedy
open Elim
variable {F : Type} [Field F] [DecidableEq F] {s : ℝ}
  {I : Type*} {X : Type} {T : I → ℝ}

theorem fixed_good {s : X → Mem Bool} {w : X → Mem F} {l : X → ℕ}
    (a : Fixed F s) (b : Fixed F w) (y : Fixed F l) :
    Fixed F (fun x => good (s x) (w x) (l x)) :=
  (a.get y).both (b.get y).isZero.neg

theorem paid_peek (r : I → ℕ) (s : I → Mem Bool) (c : I → Cache F) (t : I → ℕ)
    (hr : ∀ i, 0 < r i) (le : ∀ i, (r i:ℝ) ≤ T i)
    (total : ∀ i, (subtotal (c i):ℝ) * r i ≤ T i) :
    Paid F (fun i => (r i,s i,c i,t i)) (fun i => peek (r i) (s i) (c i) (t i)) T := by
  have h := (Budget.of_nat hr).grow le
  let A := ℕ × Mem Bool × Cache F × ℕ
  let a : I → A := fun i => (r i,s i,c i,t i)
  have u := Paid.input (F := F) (a := a) (T := T)
  have w := (u.fst.pair u.snd.snd).seq (paid_column r c t hr le total)
  let B := ℕ × Mem Bool × Mem F
  have z := Fixed.var (F := F) (X := B)
  have v := Fixed.var (F := F) (X := B × ℕ)
  have y := fixed_good v.fst.snd.fst v.fst.snd.snd v.snd
  have body := u.fst.pair (u.snd.fst.pair w)
  have j := body.seq (z.fst.argmax y (.int 0) _ h le)
  have b := (body.pair j).thenFixed ((v.snd.lt v.fst.fst).both y) h
  exact b.pair (j.pair w)

end NR53.Ordinary.Greedy
