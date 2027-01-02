import NR15.Shear.Batch

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Shear

open NR53 Finset NR15.Flag
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {X : Type}
  {T : ι → ℝ} {i j k t u v b n c p : ℕ} {δ : ℝ}
variable {x : Chart F} {q : Grid ℤ} {A : Grid F}

theorem pay_sort (z : ι → Chart F) :
    Paid F z (fun i => (order (z i),inv (z i)))
      (fun i => Merge.price (size (z i))) := by
  let a := fun i => (size (z i),key (z i))
  have v := Paid.input (F:=F) (a:=z) (T:=fun i => Merge.price (size (z i)))
  have b := v.fst.fst.fst
  have k := v.snd.snd.fst.fst
  have r := (b.pair k).seq (Merge.paid_sort (a₀:=a))
  exact r.pair ((b.pair r).seq
    (Merge.paid_inverse (fun _ => Merge.floor _) (fun _ => Merge.base _)))

def area (i j : ℕ) := (((i+1)*(j+1):ℕ):ℝ)

theorem area_one (i j : ℕ) : 1 ≤ area i j :=
  Nat.one_le_cast.mpr (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))

theorem area_ok (i j : ℕ) : (i:ℝ) ≤ area i j ∧ (j:ℝ) ≤ area i j ∧ (i:ℝ)*j ≤ area i j :=
  box_le (Nat.succ_pos i) (Nat.succ_pos j) (Nat.le_succ i) (Nat.le_succ j)
    (Nat.cast_mul _ _).symm.le

theorem pay_times (z : ι → Chart F) :
    Paid F z (fun i => times (z i)) (fun i => area (size (z i)) (len (z i))) := by
  let n := fun i => size (z i)
  let u := fun i => ((len (z i)+1:ℕ):ℝ)
  have h : Budget (fun i => area (size (z i)) (len (z i))) := fun _ => area_one _ _
  have b : Budget u := fun _ => Nat.one_le_cast.mpr (Nat.succ_pos _)
  have f := Fixed.var (F:=F) (X:=Chart F)
  refine Paid.tabulate (n:=n) (f:=fun i j => prev (z i) j (len (z i))) h b 1 ?_
    (f.fst.fst.fst.paid z h) ((Fixed.num 0).paid z h) ?_
  · intro i
    rw [Nat.cast_one,one_mul]
    exact (Nat.cast_mul _ _).symm.le.trans
      (Nat.cast_le.mpr (Nat.mul_le_mul_right _ (Nat.le_succ _)))
  let a := fun i : Tick n => (z i.1,i.2.val)
  have p := Paid.input (F:=F) (a:=a) (T:=fun i => u i.1)
  exact (p.pair p.fst.fst.snd.fst).seq (pay_prev _ (fun _ => b _)
    (fun _ => Nat.cast_le.mpr (Nat.le_succ _)))


end NR15.Shear
