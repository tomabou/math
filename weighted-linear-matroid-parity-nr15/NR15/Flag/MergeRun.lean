import NR53.FixedLogic
import NR15.Flag.MergePay

/-! A fixed comparison algorithm, uniformly charged by the input
length times one logarithm of the length. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Merge
open NR53 NR15.Run Finset
variable {F : Type} [Field F] [DecidableEq F]
    {a b c i j k t m n w : ℕ}
    {q : Mem ℤ} {x g : Mem ℕ}
    {ι : Type*} {T : ι → ℝ}


def price (n : ℕ) := ((n+2:ℕ):ℝ) * (logFactor n+1 : ℝ)

variable {a₀ : ι → ℕ × Mem ℤ}

theorem floor (n : ℕ) : 1 ≤ price n := by
  unfold price
  exact one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr (by omega)) (by simp)

theorem base (n : ℕ) : (n:ℝ) ≤ price n :=
  (Nat.cast_le.mpr (Nat.le_add_right _ 2)).trans
    (le_mul_of_one_le_right (by positivity) (by simp))

theorem log (n : ℕ) : (logFactor n:ℝ) ≤ price n :=
  (le_add_of_nonneg_right zero_le_one).trans
    (le_mul_of_one_le_left (by positivity) (Nat.one_le_cast.mpr (by omega)))

theorem paid_sort :
    Paid F a₀ (fun i => sort (a₀ i).2 (a₀ i).1) (fun i => price (a₀ i).1) := by
  let z := fun i => levels (a₀ i).2 (a₀ i).1
  let n := fun i => (a₀ i).1
  let m := fun i => logFactor (n i)+1
  let T := fun i => price (n i)
  let U := fun i => ((3*(n i+2):ℕ):ℝ)
  have t : Budget T := fun i => floor _
  have u : Budget U := fun i => Nat.one_le_cast.mpr (by omega)
  have l := (Fixed.var.fst.asInt.paid a₀ t).seq
    (NR53.paid_log F n t (fun i => log _))
  have count := l.thenFixed (Fixed.var.inc (Fixed.num 1)) t
  have start := ((Fixed.num (F:=F) 1).paid a₀ t).pair
    (Fixed.var.fst.payTab (Fixed.num 0) Fixed.right a₀ t (fun i => base _))
  refine Paid.snd (Paid.loop (s:=z) (n:=m) t u 3 ?_ count start ?_)
  · intro i
    unfold m U n price; push_cast
    exact le_of_eq (by ring)

  let a := fun j : Tick m => ((a₀ j.1,j.2.val),z j.1 j.2.val)
  let b := fun j : Tick m => U j.1
  let row := fun j : Tick m =>
    ((n j.1,(z j.1 j.2.val).1),(a₀ j.1).2,(z j.1 j.2.val).2)
  have c : Budget b := fun j => u _
  have p := Paid.input (F:=F) (a:=a) (T:=b)
  have idx : Paid F a row b := (p.fst.fst.fst.pair p.snd.fst).pair
    (p.fst.fst.snd.pair p.snd.snd)
  refine (p.thenFixed ((Fixed.num 2).times Fixed.var.snd.fst) c).pair
    (idx.seq (paid_pass c ?_ ?_))
  · intro j
    change 0 < (levels (a₀ j.1).2 (n j.1) j.2.val).1
    rw [(good ..).1]; exact pow_pos (by decide) _
  intro j
  apply Nat.cast_le.mpr
  change n j.1 + 2 * (levels (a₀ j.1).2 (n j.1) j.2.val).1 ≤ 3*(n j.1+2)
  rw [(good ..).1]
  have d : j.2.val ≤ logFactor (n j.1) := Nat.le_of_lt_succ j.2.isLt
  have t : 2^j.2.val ≤ n j.1+2 :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) d).trans
      (Nat.pow_log_le_self 2 (by omega))
  omega

end NR15.Flag.Merge
