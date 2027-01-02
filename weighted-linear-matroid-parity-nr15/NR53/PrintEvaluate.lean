import NR53.PrintFixed
import NR53.PrintSearch

/-! Both price differences and scalar corrections have bounded cost using the cumulative sums stored by the real execution. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys.Bands.Level.Print
open Finset Matrix Module Skew Skew.Hubs Front Wedge Classical Packing
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X Y : Type}
  {z : X → Cabinet F} {a : X → Index} {f : X → File F}
  {u v : X → Roll.Addr} {i j e b k l : X → ℕ} {r s : X → Bool}
  {P Q : X → Prop} [DecidablePred P] [DecidablePred Q]
  {A : I → ℝ} {y : I → X}

theorem cost_amount (p : Fixed F z) (a : Fixed F i) (d : Fixed F b) :
    Fixed F (fun x => amount (z x) (i x) (b x)) := by
  have h := p.snd.get a
  have q := Pile.fixed_cash h a (fixed_label p a (.num 0)) (p.fst.fst.fst.snd.get a)
  exact q.minus (Pile.fixed_cash (Pile.fixed_slice h d) a (fixed_label p a d) (.int 0))

theorem cost_fund (p : Fixed F z) (a : Fixed F i) (w : Fixed F j) (d : Fixed F b) :
    Fixed F (fun x => fund (z x) (i x) (j x) (b x)) :=
  (Pile.fixed_factor (Pile.fixed_slice (p.snd.get a) w)).sub
    (Pile.fixed_factor (Pile.fixed_slice (p.snd.get a) d))

theorem cost_reading (p : Fixed F z) (a : Fixed F i) (w : Fixed F j) (d : Fixed F b) :
    Fixed F (fun x => reading (z x) (i x) (j x) (b x)) :=
  Fixed.by_test (d.eq (.num 0)) (edge_cost p.fst.fst.fst.fst a w)
    (edge_cost ((p.snd.get a).snd.snd.get ((fixed_depth p a).dec d)).snd.snd.snd.fst a w)

theorem cost_fee (p : Fixed F f) (a : Fixed F u) :
    Fixed F (fun x => fee (f x) (u x)) := by
  have i := a.snd.fst
  have d := a.fst.dec (.num 1)
  have w := cost_amount p.snd.fst i (cost_last p d)
  exact Fixed.by_test (a.fst.eq p.fst) (a.snd.snd.branch (.int 1) (.int 0))
    (Fixed.by_test (a.fst.eq (.num 0))
      (cost_amount p.snd.fst i (p.snd.snd.snd.fst.get i).snd.fst)
      (a.snd.snd.branch (((Fixed.int 0).minus w).congr (fun _ => zero_sub _))
        (cost_amount p.snd.fst i (cost_first p d))))

theorem cost_len (p : Fixed F f) (a : Fixed F i) :
    Fixed F (fun x => len (f x) (i x)) :=
  ((cost_fee p (cost_arm p a (.bit false))).plus (cost_fee p (cost_arm p a (.bit true)))).clip

/-! Cost every comparison, subtraction and product after the two separation searches, without any simultaneous vector comparison. -/
def ahead (f : File F) (a c : Roll.Addr) (b : ℕ) :=
  if 0 < b ∧ showing f a b ∧ showing f c b then
    reading f.2.1 a.2.1 c.2.1 b - correction f a.2.1 c.2.1 b else 0

def inAt (f : File F) (a c : Roll.Addr) (h : ℕ) : F :=
  let q := a.1-1
  let k := c.2.1
  let b := min (last f q) h
  if k = a.2.1 ∧ top f c = last f q then -1 else
    if first f q < b ∧ showing f c b then
      (if k = a.2.1 then 1 else 0) + fund f.2.1 k (first f q) b
    else 0

theorem cost_correction (p : Fixed F f) (w : Fixed F i) (q : Fixed F k) (d : Fixed F b) :
    Fixed F (fun x => correction (f x) (i x) (k x) (b x)) := by
  have m := p.snd.snd.snd.fst.get q
  have l := cost_pivot p m.fst
  have h := cost_and (m.snd.fst.eq d) (cost_and (d.lt (cost_last p m.fst))
    (cost_and (l.lt (fixed_count p.snd.fst)) (cost_ne w l)))
  exact Fixed.by_test h
    ((cost_fund p.snd.fst w (cost_min d (cost_first p m.fst)) d).mul
      (cost_reading p.snd.fst l q d)) (.lit 0)

theorem cost_ahead (p : Fixed F f) (w : Fixed F u) (q : Fixed F v) (d : Fixed F b) :
    Fixed F (fun x => ahead (f x) (u x) (v x) (b x)) := by
  have h := cost_and ((Fixed.num 0).lt d) (cost_and (cost_show p w d) (cost_show p q d))
  exact Fixed.by_test h ((cost_reading p.snd.fst w.snd.fst q.snd.fst d).sub
    (cost_correction p w.snd.fst q.snd.fst d)) (.lit 0)

theorem cost_inAt (p : Fixed F f) (w : Fixed F u) (q : Fixed F v) (d : Fixed F b) :
    Fixed F (fun x => inAt (f x) (u x) (v x) (b x)) := by
  have a := w.fst.dec (.num 1)
  have t := cost_last p a
  have g := cost_first p a
  have r := cost_min t d
  have e := q.snd.fst.eq w.snd.fst
  exact Fixed.by_test (cost_and e ((cost_top p q).eq t)) (.lit (-1))
    (Fixed.by_test (cost_and (g.lt r) (cost_show p q r))
      ((Fixed.by_test e (.lit 1) (.lit 0)).add (cost_fund p.snd.fst q.snd.fst g r))
      (.lit 0))

theorem cost_root (p : Fixed F f) (w : Fixed F u) (q : Fixed F v) :
    Fixed F (fun x => addRoot (f x) (u x) (v x)) :=
  Fixed.by_test (cost_and (cost_show p w (.num 0)) (cost_show p q (.num 0)))
    (edge_cost p.snd.fst.fst.fst.fst.fst w.snd.fst q.snd.fst) (.lit 0)

/-! Uniform programs for a membership lookup or a matrix lookup using one or two paid separation queries. -/
def locate (f : File F) (e : ℕ) (a : Roll.Addr) (h : ℕ) : Bool :=
  if e+1 = a.1 then a.2.2 else
    if e+1 = f.1 then decide (f.2.1.1.1.1.2 a.2.1 % 2 = 1)
    else if a.1 = f.1 then false else
    decide (last f e ≤ h) && (decide (a.1 = 0) || decide (last f e < top f a))

def compute (f : File F) (a c : Roll.Addr) (p q : ℕ) : F :=
  let o := if a.2.1 < count f.2.1 then
      if c.2.1 < count f.2.1 then 0 else ahead f a c p
    else if c.2.1 < count f.2.1 then -ahead f c a q else 0
  if a.1 = f.1 then
    if c.1 = f.1 then
      if a.2.2 then (if c.2.2 then 0 else -1) else (if c.2.2 then 1 else 0)
    else 0
  else if c.1 = f.1 then 0 else
    if a.2.2 then if c.2.2 then 0 else inAt f a c p
    else if c.2.2 then -inAt f c a q else o + addRoot f a c

theorem cost_locate (p : Fixed F f) (h : Fixed F e) (w : Fixed F u) (d : Fixed F b) :
    Fixed F (fun x => locate (f x) (e x) (u x) (b x)) := by
  have j := h.inc (.num 1)
  have r := cost_last p h
  exact Fixed.by_test (j.eq w.fst) w.snd.snd
    (Fixed.by_test (j.eq p.fst)
      (Roll.parity_charge (p.snd.fst.fst.fst.fst.snd.get w.snd.fst))
      (Fixed.by_test (w.fst.eq p.fst) (.bit false)
        ((cost_le r d).both ((w.fst.eq (.num 0)).either (r.lt (cost_top p w))))))

theorem cost_compute (p : Fixed F f) (w : Fixed F u) (q : Fixed F v) (d : Fixed F b)
    (m : Fixed F e) :
    Fixed F (fun x => compute (f x) (u x) (v x) (b x) (e x)) := by
  have a := w.snd.fst.lt (fixed_count p.snd.fst)
  have c := q.snd.fst.lt (fixed_count p.snd.fst)
  have o := Fixed.by_test a (Fixed.by_test c (.lit 0) (cost_ahead p w q d))
    (Fixed.by_test c (((Fixed.lit 0).sub (cost_ahead p q w m)).congr (fun _ => zero_sub _))
      (.lit 0))
  have l := q.snd.snd
  have t := q.fst.eq p.fst
  exact Fixed.by_test (w.fst.eq p.fst)
    (Fixed.by_test t (w.snd.snd.branch (l.branch (.lit 0) (.lit (-1)))
      (l.branch (.lit 1) (.lit 0))) (.lit 0))
    (Fixed.by_test t (.lit 0)
      (w.snd.snd.branch (l.branch (.lit 0) (cost_inAt p w q d))
        (l.branch (((Fixed.lit 0).sub (cost_inAt p q w m)).congr (fun _ => zero_sub _))
          (o.add (cost_root p w q)))))

theorem paid_member (p : Fixed F f) (h : Fixed F e) (w : Fixed F u) (y : I → X) :
    Paid F y (fun t => member (f (y t)) (e (y t)) (u (y t)))
      (fun t => search (f (y t)).2.1) := by
  have l := paid_meet p (cost_pivot p h) w.snd.fst y
  have g := Fixed.var (F:=F) (X:=X × ℕ)
  exact (Paid.input.pair l).thenFixed
    (cost_locate (g.fst.seq p) (g.fst.seq h) (g.fst.seq w) g.snd) (fun _ => search_pos _)

theorem paid_value (p : Fixed F f) (w : Fixed F u) (q : Fixed F v) (y : I → X) :
    Paid F y (fun t => value (f (y t)) (u (y t)) (v (y t)))
      (fun t => search (f (y t)).2.1) := by
  have l := paid_meet p w.snd.fst q.snd.fst y
  have r := paid_meet p q.snd.fst w.snd.fst y
  have g := Fixed.var (F:=F) (X:=X × ℕ × ℕ)
  exact (Paid.input.pair (l.pair r)).thenFixed
    (cost_compute (g.fst.seq p) (g.fst.seq w) (g.fst.seq q) g.snd.fst g.snd.snd)
    (fun _ => search_pos _)

end NR53.Phys.Bands.Level.Print
