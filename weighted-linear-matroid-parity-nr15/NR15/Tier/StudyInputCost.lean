import NR15.Tier.StudyBidCost

/-! Elementary preparation of the ranked table for the long
walk and the controller's thin packet. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Study
open NR53 NR53.Phys NR53.Skew NR53.Front Finset Classical
open NR53.Branched NR15.Digit NR53.Phase NR53.Phys.Uncut
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {T : I → Stage F} {X : I → Digit.Frame F} {σ : ℝ} {k : ℕ}

abbrev Write (F : Type) := Depot F × Mem F × ℕ
abbrev Update (F : Type) := RankedGrid F × Mem F × ℕ

theorem fixed_install : Fixed F (fun y : Write F => install y.1 y.2.1 y.2.2) := by
  have v := Fixed.var (F:=F) (X:=Write F)
  have r := v.fst.fst.fst
  have w := r.fst
  have e := w.fst.pair (w.snd.fst.pair (w.snd.snd.fst.pair v.snd.fst))
  have i : Fixed F (fun y : Write F => (↑y.2.2:ℤ)) :=
    (v.snd.snd.scale (.int 1)).congr (fun _ => mul_one _)
  have m := ((e.pair r.snd).pair
    (i.pair (((Fixed.num 4).times v.snd.snd).pair (Fixed.num 0).empty)))
  exact (m.pair ((Fixed.num 0).pair (Fixed.lit 0).empty.empty)).pair v.fst.snd

theorem pay_update (y : I → Update F) {A : I → ℝ} (b : Budget A)
    (l : ∀ i, (↑((y i).2.2+1:ℕ):ℝ) ≤ A i) :
    Paid F y (fun i => updateRow (y i).1 (y i).2.1 (y i).2.2) A := by
  have e := Fixed.payTab (show Fixed F (fun z : Update F => z.2.2+1) by circuit)
    (.lit 0) (show Fixed F (fun z : Update F × ℕ => z.1.2.1 (z.2-1)) by circuit) y b l
  have w := Paid.input (F:=F) (a:=y) (T:=A)
  exact ((w.fst.fst.pair e).thenFixed
    (show Fixed F (fun z : Grid F × Mem F => store z.1 0 z.2) by circuit) b).pair w.fst.snd

abbrev layout (t : Stage F) (x : Digit.Frame F) : (ℕ × ℕ) × ℕ × ℕ := ((high t,volume t),size t x,1)

theorem pay_layout (p : 3/2 ≤ σ) (m : 2 ≤ k) :
    Paid F (fun i => issueAt (T i) (reset (T i) (X i))) (fun i => layout (T i) (X i))
      (fun i => (T i).bill σ k) := by
  let y := fun i => issueAt (T i) (reset (T i) (X i))
  let A := fun i => fee σ (T i)
  have b : Budget A := fun i => room p _
  let Y := (Input F × Carry F) × Bare F
  have r : Paid F y (fun i => (T i).rows) A :=
    (show Fixed F (fun v : Y => v.1.1.rows+extra v.1.2+extra v.1.2) by circuit).paid _ b
  have q := r.seq (Ordinary.Route.SquareRoot.paid_sqrt F _ b
    (fun i => le_trans (by unfold span;norm_cast;omega) (covers p _)))
  have a : Paid F y (fun i => high (T i)) A :=
    q.thenFixed (show Fixed F (fun z : ℕ => 40*((z+1)*(z+1))) by circuit) b
  have d : Paid F y (fun i => (T i).pairs) A :=
    (show Fixed F (fun v : Y => v.1.1.pairs+extra v.1.2) by circuit).paid _ b
  have v := (d.pair r).thenFixed (show Fixed F (fun z : ℕ × ℕ => 200*(20*(z.1+z.2))) by circuit) b
  have w := Paid.input (F:=F) (a:=y) (T:=A)
  have f := w.snd.fst.snd.snd.fst.fst.fst.fst.fst.fst
  exact ((a.pair v).pair (f.pair ((Fixed.num 1).paid y b))).grow _ (fun i => allowance p _ m)

end NR15.Tier.Study
