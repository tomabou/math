import NR15.Flag.MZThawOrder
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Macro.Migrate
open NR53 Finset NR53.Wedge.Spin.Deferred.Nested NR15.Run
open NR53.Branched (rowBits)

variable {n : ℕ} {A B : Mem Bool} {l w : Mem ℕ} {e : Fin n ≃ Fin n}
    {F : Type} [Field F] [DecidableEq F] {ι : Type*} {W : ι → ℝ}


private theorem pay_last (n : ι → ℕ) (t : ι → Mem ℕ)
    (g : Budget W) (b : ∀ i, (n i:ℝ) ≤ W i) :
    Paid F (fun i => (n i,t i)) (fun i => Refine.last (t i) (n i)) W := by
  have u := Fixed.var (X:=(ℕ × Mem ℕ)) (F:=F)
  have x := Fixed.var (X:=((ℕ × Mem ℕ) × ℕ) × Mem ℕ) (F:=F)
  exact u.fst.payScan (Fixed.num 0).empty
      (x.snd.put (x.fst.fst.snd.get x.fst.snd) x.fst.snd) _ g b

theorem paid_black (n : ι → ℕ) (A : ι → Mem Bool)
    (g : Budget W) (b : ∀ i, (n i:ℝ) ≤ W i) :
    Paid F (fun i => (n i,A i)) (fun i => black (n i) (A i)) W := by
  have u := Fixed.var (F:=F) (X:=ℕ × Mem Bool)
  have a := u.fst.enumerate (show Fixed F (fun x : (ℕ × Mem Bool) × ℕ =>
    x.1.2 x.2) by circuit) (fun i => (n i,A i)) g b
  have c := u.fst.enumerate (show Fixed F (fun x : (ℕ × Mem Bool) × ℕ =>
    !x.1.2 x.2) by circuit) (fun i => (n i,A i)) g b
  have sz := u.fst.paid (fun i => (n i,A i)) g
  have v := Fixed.var (F:=F) (X:=ℕ × Ids × Ids)
  have t := (sz.pair (a.pair c)).seq (v.fst.payTab (.num 0)
    (show Fixed F (fun x : (ℕ × Ids × Ids) × ℕ =>
      concatenate x.1.2.1 x.1.2.2 x.2) by circuit) _ g b)
  exact a.fst.pair (t.pair ((sz.pair t).seq (pay_last _ _ g b)))

theorem paid_thaw (n : ι → ℕ) (A B : ι → Mem Bool) (l w : ι → Mem ℕ)
    (g : Budget W) (b : ∀ i, (n i:ℝ) ≤ W i) :
    Paid F (fun i => (n i,A i,B i,l i,w i)) (fun i => thaw (n i) (A i) (B i) (l i) (w i)) W := by
  have z := Paid.input (F:=F) (a:=fun i => (n i,A i,B i,l i,w i)) (T:=W)
  have a := (z.fst.pair z.snd.fst).seq (paid_black n A g b)
  have c := (z.fst.pair z.snd.snd.fst).seq (paid_black n B g b)
  let X := ℕ × Mem Bool × Mem ℕ × Mem ℕ × Mem ℕ
  have u := Fixed.var (F:=F) (X:=X)
  have t := (z.fst.pair (z.snd.fst.pair (z.snd.snd.snd.snd.pair (a.snd.snd.pair c.snd.fst)))).seq
    (u.fst.payTab (.num 0) (show Fixed F (fun x : X × ℕ =>
      if x.1.2.1 x.2 then x.1.2.2.1 x.2 else x.1.2.2.2.2 (x.1.2.2.2.1 x.2)) by circuit) _ g b)
  exact t.pair ((z.fst.pair t).seq (pay_last _ _ g b))

end NR15.Flag.Macro.Migrate
