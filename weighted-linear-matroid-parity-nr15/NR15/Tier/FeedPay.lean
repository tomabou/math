import NR15.Tier.Feed
/-! Program for a sparse matrix times arbitrary external tests. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Feed
open NR53 NR15.Rect Trim
variable {F S : Type} [Field F] [DecidableEq F] {I : Type*}
  (x : I → Input F S) (p : ∀ i, 0 < h (x i)) (b : ∀ i, m (x i) ≤ h (x i))
  (Q : S → Grid F) (q : Fixed F (fun w : (S × ℕ) × ℕ => Q w.1.1 w.1.2 w.2))

include p b

theorem left : Paid F x (fun i => mainLeft (G (x i)) (d (x i)) (c (x i)).1)
    (fun i => rate (x i)) := by
  let a := Paid.input (F:=F) (a:=x) (T:=fun i => rate (x i))
  have u := budget x p
  have r := a.snd.snd.fst.pair (((Fixed.lit (0:F)).empty.empty.paid x u).pair a.snd.snd.snd.snd)
  exact ((a.fst.snd.pair a.snd.fst).pair r).seq
    (Trim.paid_left _ _ _ u (area x p b (blank S)))

include q

theorem right : Paid F x (fun i => mainRight (table Q (x i))) (fun i => rate (x i)) := by
  let z := Fixed.var (F:=F) (X:=(Input F S × ℕ) × ℕ)
  let a := z.fst.fst.snd.snd
  have v := area x p b Q
  exact Fixed.payRect Fixed.right.snd.snd.snd.fst.fst Fixed.right.snd.fst.fst
    (((a.snd.fst.pair (a.fst.snd.get z.snd)).pair (a.snd.snd.fst.snd.get z.fst.snd)).seq q)
    _ (budget x p) (fun i => ⟨v.mid i,v.cols i,v.right i⟩)

theorem assembled (H : I → Grid F) :
    Paid F (fun i => (x i,H i))
      (fun i => Trim.assembled (G (x i)) (H i) (d (x i)) (table Q (x i)))
      (fun i => rate (x i)) := by
  let z := Fixed.var (F:=F) (X:=((Input F S × Grid F) × ℕ) × ℕ)
  let a := z.fst.fst.fst.snd.snd
  let j := a.fst.snd.get z.snd
  have f := fixed_piece Q q z.fst.fst.fst.snd.fst z.fst.snd j
    (a.snd.snd.snd.fst.get j) a.snd.fst
  have g := fixed_piece Q q z.fst.fst.fst.snd.fst z.fst.snd j
    (a.snd.snd.snd.snd.get j) a.snd.fst
  have v := area x p b Q
  exact Fixed.payRect Fixed.left.fst.snd Fixed.left.snd.snd.fst.fst
    ((((z.fst.fst.snd.get z.fst.snd).get z.snd).add f).add g)
    _ (budget x p) (fun i => ⟨v.rows i,v.cols i,v.dst i⟩)

theorem paid : Paid F x (fun i => run Q (x i)) (fun i => rate (x i)) := by
  let a := Paid.input (F:=F) (a:=x) (T:=fun i => rate (x i))
  have r := (a.fst.snd.pair a.fst.fst).pair (a.snd.snd.snd.snd.fst.fst.pair a.snd.snd.fst.fst)
  have v := (r.pair ((left x p b).pair (right x p b Q q))).seq (Panel.paid _ p b)
  exact (a.pair v).seq (assembled x p b Q q _)

end NR15.Tier.Feed
