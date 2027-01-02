import NR15.Shear.Key

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Shear

open NR53 Finset NR15.Flag
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {X : Type}
  {T : ι → ℝ} {i j k t u v b n c p : ℕ} {δ : ℝ}
variable {x : Chart F} {q : Grid ℤ} {A : Grid F}

theorem pay_initial (z : ι → Chart F × ℕ) (h : Budget T)
    (a : ∀ i, (len (z i).1:ℝ) ≤ T i) :
    Paid F z (fun i => initial (z i).1 (z i).2) T := by
  have f : Fixed F (fun w : ((Chart F × ℕ) × ℕ) × Pick =>
      save w.1.1.1 w.1.1.2 w.1.2 w.2) := by simp only [save,ite_and]; circuit
  have s : Fixed F (fun _ : Chart F × ℕ => ((false,false,0) : Pick)) := by circuit
  exact (Fixed.var.fst.fst.snd.fst.payScan s f z h a).snd.snd

theorem pay_keyed (z : ι → Chart F) :
    Paid F z (fun i => keyed (z i)) (fun i => area (size (z i)) (len (z i))) := by
  let n := fun i => size (z i)
  let u := fun i => ((len (z i)+1:ℕ):ℝ)
  have h : Budget (fun i => area (size (z i)) (len (z i))) := fun _ => area_one _ _
  have b : Budget u := fun _ => Nat.one_le_cast.mpr (Nat.succ_pos _)
  have x := Paid.input (F:=F) (a:=z) (T:=fun i => area (size (z i)) (len (z i)))
  refine x.fst.pair (x.snd.fst.pair ((Paid.pair ?_ x.snd.snd.fst.snd).pair x.snd.snd.snd))
  refine Paid.tabulate (n:=n) (f:=fun i => initial (z i)) h b 1 ?_
    x.fst.fst.fst ((Fixed.int 0).paid z h) ?_
  · intro i
    rw [Nat.cast_one,one_mul]
    exact (Nat.cast_mul _ _).symm.le.trans
      (Nat.cast_le.mpr (Nat.mul_le_mul_right _ (Nat.le_succ _)))
  exact pay_initial (fun i : Tick n => (z i.1,i.2.val)) (fun _ => b _)
    (fun _ => Nat.cast_le.mpr (Nat.le_succ _))


end NR15.Shear
