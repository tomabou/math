import NR53.RollPopCost
import NR53.RollLayer

/-! All level and port queries use a bounded number of scalar
and single-cell operations. Parity uses the signed half primitive. -/
set_option autoImplicit false
namespace NR53.Phys.Roll
open Matrix Finset Skew Skew.Hubs Front
variable {F : Type} [Field F] {n : ℕ}
variable [DecidableEq F] {X : Type}
  {x : X → Layer F} {f : X → File F} {y : X → Page F}
  {i j e : X → ℕ} {u v : X → Addr} {b : X → Bool}

theorem parity_charge {t : X → ℤ} (r : Fixed F t) :
    Fixed F (fun k => decide (t k % 2 = 1)) := by
  apply ((r.minus ((Fixed.num 2).scale r.half)).sameInt (.int 1)).congr
  intro k
  simp only [Nat.cast_ofNat]
  exact congrArg (fun z : ℤ => decide (z = 1)) (by omega)

theorem group_cost (w : Fixed F y) (r : Fixed F i) :
    Fixed F (fun k => group (y k) (i k)) :=
  w.fst.branch (.num 0) (w.snd.snd.fst.fst.snd.fst.get r)

theorem piece_cost (w : Fixed F y) (r : Fixed F i) :
    Fixed F (fun k => inPiece (y k) (i k)) :=
  w.fst.branch (parity_charge (w.snd.snd.fst.snd.fst.get r))
    ((w.snd.snd.fst.fst.snd.fst.get r).eq w.snd.fst)

theorem length_cost (w : Fixed F y) : Fixed F (fun k => len (y k)) :=
  w.fst.branch (.num 1) (w.snd.snd.fst.snd.snd.get w.snd.fst).fst

theorem sign_cost (w : Fixed F y) : Fixed F (fun k => sign (y k)) :=
  w.fst.branch (.int 1) (Fixed.by_test (w.snd.fst.lt w.snd.snd.fst.fst.fst.snd)
    (.int 1) (.int (-1)))

theorem price_cost (w : Fixed F y) : Fixed F (fun k => price (y k)) :=
  w.fst.branch (.int (-1)) ((w.snd.snd.fst.snd.fst.get w.snd.fst).minus (length_cost w).asInt)

theorem fee_cost (w : Fixed F f) (r : Fixed F u) : Fixed F (fun k => fee (f k) (u k)) := by
  have e := w.snd.snd.snd.get r.fst
  have q := price_cost e
  exact Fixed.by_test (r.fst.eq (.num 0)) (w.snd.fst.get r.snd.fst)
    (r.snd.snd.branch (((Fixed.int 0).minus q).congr (fun _ => zero_sub _))
      (q.plus (length_cost e).asInt))

theorem member_cost (w : Fixed F f) (l : Fixed F e) (r : Fixed F u) :
    Fixed F (fun k => member (f k) (e k) (u k)) :=
  Fixed.by_test (r.fst.lt l) (piece_cost (w.snd.snd.snd.get l) r.snd.fst)
    ((r.fst.eq l).both r.snd.snd)

theorem ordinary_cost (l : Fixed F i) : Fixed F (fun k => ordinary (i k)) :=
  (Fixed.num 0).pair (l.pair (.bit false))

end NR53.Phys.Roll
