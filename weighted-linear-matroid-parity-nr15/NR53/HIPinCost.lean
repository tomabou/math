import NR53.CoordPivot

/-! Division uses the checked scalar primitive. The two lookups in
the contraction structure are charged on every use. -/
set_option autoImplicit false
namespace NR53.Ordinary.HI
variable {F : Type} [Field F] [DecidableEq F]
variable {I : Type*} {X : Type} {T U : I → ℝ}
variable {q : I → X} {a : I → MapKey} {p : I → Pin}
  {G : I → Grid F} {i j : I → ℕ}

theorem fixed_same {m n : X → Bool} (u : Fixed F m) (v : Fixed F n) :
    Fixed F (fun z => decide (m z = n z)) :=
  (u.xor v).neg.congr fun z => by cases m z <;> cases n z <;> rfl

theorem fixed_rule :
    Fixed F (fun z : (Pin × Grid F) × (ℕ × ℕ) × Bool × Bool =>
      rule z.1.1 z.1.2 z.2.1.1 z.2.1.2 z.2.2.1 z.2.2.2) := by
  have w := Fixed.var (F := F) (X := (Pin × Grid F) × (ℕ × ℕ) × Bool × Bool)
  have l := w.fst.fst.fst
  have o := w.fst.fst.snd.fst
  have t := w.fst.fst.snd.snd
  have u := t.branch l.fst l.snd
  have v := t.branch l.snd l.fst
  have x := w.snd.fst.fst
  have y := w.snd.fst.snd
  have A := w.fst.snd
  have lft := x.eq (t.branch o.snd o.fst)
  have rgt := y.eq (t.branch o.fst o.snd)
  have a := Fixed.by_test (fixed_same w.snd.snd.fst t.neg) ((A.get x).get v) (.lit 0)
  have b := Fixed.by_test (fixed_same w.snd.snd.snd t) ((A.get u).get y) (.lit 0)
  have r := ((Fixed.lit 1).div ((A.get u).get v)).congr (fun _ => one_div _)
  have ar := a.mul r
  have nar := ((Fixed.lit 0).sub ar).congr (fun _ => zero_sub _)
  exact Fixed.by_test lft (Fixed.by_test rgt r (r.mul b))
    (Fixed.by_test rgt nar (((A.get x).get y).sub (ar.mul b)))

theorem paid_tagged (ha : Paid F q a T) (hp : Paid F q p T) (hi : Paid F q i T)
    (h : Budget T) (lim : ∀ z, ((a z).1:ℝ) ≤ T z) :
    Paid F q (fun z => tagged (a z) (p z) (i z)) T :=
  ((Union.paid_find ha.snd ha.fst hi h lim).pair hp.snd.fst.fst).thenFixed
    (Fixed.left.eq Fixed.right) h

theorem paid_replacement (ha : Paid F q a T) (hp : Paid F q p T) (hg : Paid F q G T)
    (hi : Paid F q i T) (hj : Paid F q j T) (h : Budget T) (lim : ∀ z, ((a z).1:ℝ) ≤ T z) :
    Paid F q (fun z => replacement (a z) (p z) (G z) (i z) (j z)) T :=
  ((hp.pair hg).pair ((hi.pair hj).pair
    ((paid_tagged ha hp hi h lim).pair (paid_tagged ha hp hj h lim)))).thenFixed fixed_rule h

end NR53.Ordinary.HI
