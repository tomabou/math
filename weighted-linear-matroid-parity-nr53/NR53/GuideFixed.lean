import NR53.Bloom
import NR53.ShelfCost
import NR53.TripleCost

/-! The reserve address, partner, side and frame projections use
only scalar arithmetic and individual array reads. -/
set_option autoImplicit false
namespace NR53.Ordinary.HI
variable {F : Type} [Field F] [DecidableEq F]
variable {I : Type*} {X : Type} {T U : I → ℝ}
variable {u : X → Frame F} {p : X → Guidebook} {i j n : X → ℕ}

theorem fixed_widthOf (h : Fixed F p) : Fixed F (fun x => widthOf (p x)) :=
  (((Fixed.num 2).times h.fst.fst).inc h.fst.snd.fst).inc
    ((Fixed.num 2).times (h.fst.snd.snd.inc (.num 1)))

theorem fixed_baseAt (h : Fixed F p) (x : Fixed F i) :
    Fixed F (fun u => baseAt (p u) (i u)) := by
  have v := (Fixed.num 2).times h.fst.fst
  have w := v.inc h.fst.snd.fst
  exact Fixed.by_test (x.lt v) (h.snd.snd.fst.get (x.quot (.num 2))) (Fixed.by_test (x.lt w)
    (.bit true) (((x.dec w).rem (.num 2)).eq (.num 1)))

theorem fixed_mateAt (h : Fixed F p) (x : Fixed F i) :
    Fixed F (fun u => mateAt (p u) (i u)) := by
  have v := (Fixed.num 2).times h.fst.fst
  have w := v.inc h.fst.snd.fst
  have pivot := Fixed.by_test (x.lt v) (.num 0) w
  have use : Fixed F (fun z => decide (i z < 2*(p z).1.1 ∨ 2*(p z).1.1+(p z).1.2.1 ≤ i z)) :=
    ((x.lt v).either (w.atMost x)).congr (by intro z; simp)
  exact Fixed.by_test use
    (Fixed.by_test (((x.dec pivot).rem (.num 2)).eq (.num 0)) (x.inc (.num 1)) (x.dec (.num 1))) x

theorem fixed_newId {v : X → Bool} (h : Fixed F p) (x : Fixed F i) (b : Fixed F v) :
    Fixed F (fun u => newId (p u) (i u) (v u)) :=
  ((((Fixed.num 2).times h.fst.fst).inc h.fst.snd.fst).inc
    ((Fixed.num 2).times (x.rem (h.fst.snd.snd.inc (.num 1))))).inc b.ofBool

theorem fixed_makePin (h : Fixed F p) (m : Fixed F n) (x : Fixed F i) (y : Fixed F j) :
    Fixed F (fun u => makePin (p u) (n u) (i u) (j u)) := by
  have r := fixed_baseAt h x
  exact (x.pair y).pair (((fixed_newId h m r.neg).pair (fixed_newId h m r)).pair r)

theorem fixed_index (w : Fixed F u) : Fixed F (fun i => index (u i)) := by
  have b := w.snd.snd.snd
  exact w.fst.snd.fst.pair (b.fst.fst.pair (b.fst.snd.pair b.snd.snd.fst))

theorem fixed_wrap (w : Fixed F u) : Fixed F (fun i => wrap (u i)) := by
  have nil : Fixed F (fun _ : X => blank) := (Fixed.num 0).pair Tape.fixed_nil
  exact (Fixed.num 0).pair (w.snd.snd.snd.snd.fst.pair (nil.pair (nil.pair w)))

end NR53.Ordinary.HI
