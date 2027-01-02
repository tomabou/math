import NR53.UncutThin

/-! The control program never materializes a rectangle. All loops here are scalar passes over axes. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys.Uncut
open Front Front.Look
variable {F : Type} [Field F] [DecidableEq F] {n m : ℕ}
  {I : Type*} {T : I → ℝ} {z : Cabinet F} {a : MapData F} {u : Data F}
  {x : I → Cabinet F} {b : I → MapData F} {d : I → ℕ} {r : I → Packet F}
  {w : I → Mid F} {v : Held.Frame F} {s : Pocket F}

theorem arm_paid (h : Budget T) (l : ∀ i, ((x i).1.1.1.1.1.1:ℝ) ≤ T i) :
    Paid F x (fun i => armed (x i)) T := by
  have b := Paid.input (F:=F) (a:=x) (T:=T)
  have u := Fixed.var (F:=F) (X:=Cabinet F)
  have v := Fixed.var (F:=F) (X:=Cabinet F × ℕ)
  have w := (v.fst.snd.get v.snd).fst
  have q := u.fst.fst.fst.fst.fst.fst.payTab (.num 0)
    (.by_test (w.eq (.num 0)) v.fst.fst.fst.snd.snd.fst w) x h l
  exact b.fst.fst.fst.pair (b.fst.fst.snd.fst.pair (b.fst.fst.snd.snd.fst.pair q))

theorem thin_packet : Fixed F (thinPacket (F:=F)) := by
  have u := Fixed.var (F:=F) (X:=Packet F)
  have q := u.fst.fst.fst
  have a := q.fst.pair (q.snd.fst.pair ((Fixed.lit 0).empty.empty.pair q.snd.snd.snd))
  exact ((a.pair u.fst.fst.snd).pair (u.fst.snd.fst.pair
    (u.fst.snd.snd.fst.pair (Fixed.num 0).empty))).pair
      ((Fixed.num 0).pair (Fixed.lit 0).empty.empty)

theorem thin_send_paid (h : Budget T) (l : ∀ i, ((r i).1.1.1.1.1:ℝ) ≤ T i) :
    Paid F (fun i => (r i,b i,d i))
      (fun i => thinPacket (send (r i) (b i) (d i))) T := by
  let j := fun i => (r i,b i,d i)
  have u := Fixed.var (F:=F) (X:=Commit F)
  have y := Fixed.var (F:=F) (X:=Commit F × ℕ)
  have a := u.fst.fst.fst.fst
  have f := y.fst.fst.fst.fst.fst
  have g := y.fst.snd.fst
  have w := (wide_at_cost g y.snd).branch (mark_cost g y.snd) (f.snd.fst.get y.snd)
  have k := a.fst.fst.payTab (.num 0) w j h l
  have c := a.fst.fst.payTab (.lit 0) (ray_cost f g y.snd) j h l
  have m := a.fst.fst.payTab (.int 0)
    ((y.fst.fst.fst.fst.snd.get y.snd).plus
      (y.fst.snd.snd.scale (rate_cost g y.snd))) j h l
  have p := (Fixed.lit 0).empty.empty.paid (F:=F) j h
  have o := ((Fixed.num 0).pair (Fixed.lit 0).empty.empty).paid (F:=F) j h
  have y' := (a.fst.paid j h).pair (k.pair (p.pair c))
  have r' := u.fst.fst.snd
  have z := (r'.fst.minus u.snd.snd.asInt).pair
    ((r'.snd.fst.dec u.snd.snd).pair (Fixed.num 0).empty)
  exact ((y'.pair m).pair (z.paid j h)).pair o

/-! One forward change and one restoration of all metadata, including every blocked-axis test, push and pop. -/
theorem forward_paid (h : Budget T) (l : ∀ i, ((x i).1.1.1.1.1.1:ℝ) ≤ T i) :
    Paid F (fun i => (x i,b i,d i)) (fun i => forward (x i) (b i) (d i)) T := by
  let j := fun i => (x i,b i,d i)
  have u := Fixed.var (F:=F) (X:=Writing F)
  have w := Fixed.var (F:=F) (X:=(Writing F × ℕ) × Mem Bool)
  have t := u.fst.fst.fst.fst.fst.fst.fst.payScan (Fixed.bit false).empty
    (w.snd.put (badMark_cost w.fst.fst.fst.fst.fst.fst.fst w.fst.fst.snd.fst w.fst.snd)
      (Fixed.bit true)) j h l
  let f := fun i => (j i,blocked (x i).1.1.1.1 (b i))
  have y := Fixed.var (F := F) (X := Writing F × Mem Bool)
  have v := Fixed.var (F := F) (X := (Writing F × Mem Bool) × ℕ)
  have b := y.fst.fst.fst.fst.fst.fst.fst.fst.payTab ((Fixed.bit false).pair blank_cost)
    (install_cost v.fst.snd v.fst.fst.fst.fst.fst.fst.fst v.fst.fst.snd.fst v.fst.fst.snd.snd v.snd
      (v.fst.fst.fst.snd.get v.snd)) f h l
  exact ((u.fst.fst.pair u.snd).paid j h |>.seq (thin_send_paid h l)).pair ((Paid.input.pair t).seq b)

theorem backward_paid (h : Budget T) (l : ∀ i, ((w i).1.1.1.1.1.1:ℝ) ≤ T i) :
    Paid F w (fun i => backward (w i)) T := by
  have u := Fixed.var (F:=F) (X:=Mid F)
  have v := Fixed.var (F:=F) (X:=Mid F × ℕ)
  have k := u.fst.fst.fst.fst.fst
  have f := v.fst.fst.fst.fst.fst
  have e := k.fst.payTab (.num 0) (fromPin_cost f v.fst.snd v.snd) w h l
  have s := k.fst.payTab (.lit 0) (undoRow_cost f v.fst.snd f.snd.snd.snd v.snd) w h l
  have r := k.fst.payTab blank_cost (pop_cost v.fst.snd v.snd) w h l
  have t := (Fixed.lit 0).empty.empty.paid (F:=F) w h
  have y := (k.paid w h).pair (e.pair (t.pair s))
  have q := u.fst.fst
  have z := ((q.snd.fst.pair (q.snd.snd.fst.pair (Fixed.num 0).empty)).pair
    ((Fixed.num 0).pair (Fixed.lit 0).empty.empty)).paid w h
  exact (((y.pair (q.fst.snd.paid w h)).pair z.fst).pair z.snd).pair r

end NR53.Phys.Uncut
