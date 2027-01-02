import NR15.Loom.Region

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Loom

open NR53 NR53.Front NR15.Rake Finset
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {X V : Type} {T : ι → ℝ}
  {i j k l n m h r t : ℕ} {a : Desk F} {x : Front.Data F}
  {y : Drive F} {z : MapData F} {f : Mem ℕ}

def clean (x : Front.Data F) := rare x x.2.2.1

theorem trim (s : ι → PricedData F)
    (w : ∀ i, Limit (s i).1 (T i)) (q : ∀ i, clean (s i).1) :
    Paid F s (fun i => Front.trim (s i).1 (s i).2) T := by
  have b : Budget T := fun i => (w i).one
  have u := Fixed.var (F := F) (X := PricedData F)
  have y := Fixed.var (F := F) (X := (PricedData F × ℕ) × ℕ)
  have v := y.fst.fst.snd
  have i := y.fst.snd
  have j := y.snd
  have l := ((v.get i).plus (v.get j)).sameInt (.int 0)
  have cell := Fixed.by_test l ((y.fst.fst.fst.snd.snd.fst.get i).get j) (.lit 0)
  have a : ∀ i, rare (s i).1 (trimCell (s i).1 (s i).2) := by
    intro i k t r e h
    simp [trimCell,q i k t r e h]
  have m := pay_grid u.fst cell w a
  exact (u.fst.fst.paid s b).pair ((u.fst.snd.fst.paid s b).pair
    (m.pair (u.fst.snd.snd.snd.paid s b)))

theorem lit (s : ι → Drive F)
    (w : ∀ i, Limit (s i).1.1 (T i)) (q : ∀ i, clean (s i).1.1) :
    Paid F s (fun i => litData (s i)) T := by
  have b : Budget T := fun i => (w i).one
  have u := Paid.input (F := F) (a := s) (T := T)
  have d := u.fst.seq (trim _ w q)
  have a := Fixed.var (F := F) (X := Drive F)
  have v := Fixed.var (F := F) (X := Drive F × ℕ)
  have f := v.fst.fst
  have e := (v.fst.snd.fst.plus (f.snd.get v.snd)).sameInt (.int 0)
  have t := Fixed.by_test e (f.fst.snd.snd.snd.get v.snd) (.lit 0)
  have r := a.fst.fst.fst.fst.payTab (.lit 0) t s b (fun i => (w i).total)
  exact d.fst.pair (d.snd.fst.pair (d.snd.snd.fst.pair r))

theorem root (s : ι → Drive F)
    (w : ∀ i, Limit (s i).1.1 (T i)) (q : ∀ i, clean (s i).1.1)
    (p : ∀ i, Scan.Sound (litData (s i))) :
    Paid F s (fun i => rootMap (s i)) T := by
  have d := lit s w q
  have b : Budget T := fun i => (w i).one
  exact (d.pair (d.seq (pay_fast _ p (fun i => (w i).price)))).seq
    (reselect_paid _ b (fun i => (w i).black) (fun i => (w i).total))


end NR15.Loom
