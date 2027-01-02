import NR15.Contact.Size

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Contact

open NR53 NR53.Skew NR53.Wedge NR53.Wedge.Spin Matrix Finset NR15.Flag
variable {F : Type} [Field F] [DecidableEq F] {n m r w h k g : ℕ}
  {A C : Matrix (Fin n) (Fin n) F} {X : List (Fin n)} {s : Fin n → Bool}
  {Z : ℕ → Fin n → F} {π : Aux.Table F} {x : Flip.Request F} {i j : Fin n}
  {I : Type*} {δ : ℝ}

theorem total_fixed : Fixed F (total (F:=F)) := by
  have b := Fixed.var (X:=Box F) (F:=F)
  exact b.fst.fst.fst.inc b.snd.fst.fst

theorem shade_fixed : Fixed F (fun x : Box F × ℕ => shade x.1 x.2) := by
  have v := Fixed.var (X:=Box F × ℕ) (F:=F)
  have n := v.fst.fst.fst.fst
  exact (v.snd.lt n).by_test (v.fst.fst.fst.snd.fst.get v.snd)
    ((v.snd.dec n).lt v.fst.snd.fst.snd)

theorem read_fixed : Fixed F (fun x : (Box F × ℕ) × ℕ => read x.1.1 x.1.2 x.2) := by
  have v := Fixed.var (X:=(Box F × ℕ) × ℕ) (F:=F)
  have x := v.fst.fst
  have n := x.fst.fst.fst
  have i := v.fst.snd
  have j := v.snd
  have a := x.snd.snd
  exact (i.lt n).by_test ((j.lt n).by_test ((x.fst.fst.snd.snd.get i).get j)
    ((a.snd.fst.get i).get (j.dec n))) ((j.lt n).by_test
    ((a.fst.get (i.dec n)).get j) ((a.snd.snd.get (i.dec n)).get (j.dec n)))

theorem pay_amend (b : I → Box F) {T : I → ℝ} (h : Budget T)
    (l : ∀ i, (span (b i):ℝ) ≤ T i ∧ (total (b i):ℝ) ≤ T i ∧
      (span (b i):ℝ) * total (b i) ≤ T i) :
    Paid F b (fun i => amend (b i)) T := by
  have u := Fixed.var (X:=Box F) (F:=F)
  have k := Fixed.var (X:=Box F × ℕ) (F:=F)
  have w := Fixed.var (X:=Box F × Mem Bool) (F:=F)
  have t := Fixed.var (X:=((Box F × Mem Bool) × ℕ) × ℕ) (F:=F)
  let y := fun i => (b i,colors (b i))
  have c : Paid F b (fun i => colors (b i)) T :=
    total_fixed.payTab (.bit false) shade_fixed b h fun _ => (l _).2.1
  have d := u.fst.fst.fst.payTab (.bit false) (k.fst.fst.snd.get k.snd) b h (fun i =>
    (Nat.cast_le.mpr (Nat.le_add_right _ _)).trans (l i).2.1)
  have g := pay_selected (a:=y) (w.fst.seq total_fixed) w.snd
    (((t.fst.fst.fst.pair t.fst.snd).pair t.snd).seq read_fixed) h l
  exact (((total_fixed.paid b h).pair (c.pair ((Paid.input.pair c).seq g)))).pair d


end NR15.Contact
