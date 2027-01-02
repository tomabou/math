import NR15.Tide.Panel

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tide

open NR53 NR53.Front NR15.Rake NR15.Loom Finset
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {X V : Type} {T : ι → ℝ}
  {i j k l n m h r t : ℕ} {a : Desk F} {x : Front.Data F}
  {y : Drive F} {z : MapData F} {f : Mem Bool} {K : ι → Mem Bool}
  {v : ℝ} {s : Cabinet F}

theorem trim (s : ι → PricedData F)
    (w : ∀ i, Islet.Allowed (s i).1 (K i) (T i)) (q : ∀ i, clear (s i).1 (K i)) :
    Paid F (fun i => (s i,K i)) (fun i => Front.trim (s i).1 (s i).2) T := by
  have b : Budget T := fun i => (w i).one
  have u := Fixed.var (F := F) (X := PricedData F)
  have y := Fixed.var (F := F) (X := (PricedData F × ℕ) × ℕ)
  have v := y.fst.fst.snd
  have i := y.fst.snd
  have j := y.snd
  have l := ((v.get i).plus (v.get j)).sameInt (.int 0)
  have cell := Fixed.by_test l ((y.fst.fst.fst.snd.snd.fst.get i).get j) (.lit 0)
  have a : ∀ i, rare (page (s i).1 (K i)) (trimCell (s i).1 (s i).2) := by
    intro i k t r e h
    simp [trimCell,q i k t r e h]
  have m := grid (s:=s) u.fst cell w a
  have z := Paid.input (F:=F) (a:=fun i => (s i,K i)) (T:=T)
  exact z.fst.fst.fst.pair (z.fst.fst.snd.fst.pair (m.pair z.fst.fst.snd.snd.snd))

theorem lit (s : ι → Drive F)
    (w : ∀ i, Islet.Allowed (s i).1.1 (K i) (T i)) (q : ∀ i, clear (s i).1.1 (K i)) :
    Paid F (fun i => (s i,K i)) (fun i => litData (s i)) T := by
  have b : Budget T := fun i => (w i).one
  have z := Paid.input (F:=F) (a:=fun i => (s i,K i)) (T:=T)
  have d := (z.fst.fst.pair z.snd).seq (Tide.trim _ w q)
  have a := Fixed.var (F := F) (X := Drive F)
  have v := Fixed.var (F := F) (X := Drive F × ℕ)
  have f := v.fst.fst
  have e := (v.fst.snd.fst.plus (f.snd.get v.snd)).sameInt (.int 0)
  have t := Fixed.by_test e (f.fst.snd.snd.snd.get v.snd) (.lit 0)
  have r := a.fst.fst.fst.fst.payTab (.lit 0) t s b (fun i => (w i).total)
  exact d.fst.pair (d.snd.fst.pair (d.snd.snd.fst.pair (z.fst.seq r)))

theorem root (s : ι → Drive F)
    (w : ∀ i, Islet.Allowed (s i).1.1 (K i) (T i)) (q : ∀ i, clear (s i).1.1 (K i))
    (p : ∀ i, Islet.Closed (litData (s i)) (K i)) :
    Paid F (fun i => (s i,K i)) (fun i => rootMap (s i)) T := by
  have d := Tide.lit s w q
  have b : Budget T := fun i => (w i).one
  exact (d.pair ((d.pair Paid.input.snd).seq
    (Islet.pay_scan (s:=fun i => (litData (s i),K i)) (fun i => ⟨(p i).shape,(w i).due⟩) p))).seq
    (reselect_paid _ b (fun i => (w i).black) (fun i => (w i).total))

end NR15.Tide
