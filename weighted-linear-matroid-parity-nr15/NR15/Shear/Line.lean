import NR15.Shear.Lookup

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Shear

open NR53 Finset NR15.Flag
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {X : Type}
  {T : ι → ℝ} {i j k t u v b n c p : ℕ} {δ : ℝ}
variable {x : Chart F} {q : Grid ℤ} {A : Grid F}

open NR15.Run
abbrev Line (F : Type) := (Chart F × Grid F) × Lookup
abbrev Address (F : Type) := Line F × ℕ

def start (v : Address F) :=
  if v.1.2.1.2 = 0 then old v.1.1.1 v.1.2.1.1 v.2 else v.1.1.2 (v.1.2.1.2-1) v.2
def term (v : Address F) (t : ℕ) :=
  coef v.1.1.1 v.1.2.1.1 (v.1.2.2.2 t) * v.1.1.2 (v.1.2.2.2 t) v.2

theorem scanned (v : Address F) (n : ℕ) :
    scan (start v) (fun t z => z + term v t) n =
      start v + ∑ t : Fin n, term v t.val := by
  rw [Fin.sum_univ_eq_sum_range (term v)]
  induction n with
  | zero => simp [scan]
  | succ n ih => rw [scan,ih,sum_range_succ,add_assoc]

theorem pay_value (z : ι → Address F) (h : Budget T)
    (a : ∀ i, ((z i).1.2.2.1:ℝ) ≤ T i) :
    Paid F z (fun i => value (z i).1.1.1 (z i).1.1.2 (z i).1.2 (z i).2) T := by
  have b : Fixed F (@start F) := by circuit
  have r : Fixed F (fun v : (Address F × ℕ) × F => v.2 + term v.1.1 v.1.2) := by circuit
  exact (Fixed.var.fst.snd.snd.fst.payScan b r z h a).congr (fun i => scanned _ _)

theorem pay_line (z : ι → Line F) (w : ι → ℕ) (h : Budget T)
    (d : ∀ i, (z i).2.2.1 ≤ w i) (b : ∀ i, ((cols (z i).1.1 * (w i+1):ℕ):ℝ) ≤ T i) :
    Paid F z (fun i => line (z i).1.1 (z i).1.2 (z i).2) T := by
  let U := fun i => ((w i+1:ℕ):ℝ)
  have u : Budget U := fun i => Nat.one_le_cast.mpr (Nat.succ_pos _)
  have f := (Fixed.var (F:=F) (X:=Line F)).fst.fst.fst.fst.snd
  refine Paid.tabulate (n:=fun i => cols (z i).1.1)
    (f:=fun i => value (z i).1.1 (z i).1.2 (z i).2) h u 1
    (fun i => by rw [Nat.cast_one,one_mul]; exact (Nat.cast_mul _ _).symm.le.trans (b i))
    (f.paid z h) ((Fixed.lit 0).paid z h) ?_
  exact pay_value _ (fun i => u _) (fun i =>
    Nat.cast_le.mpr ((d _).trans (Nat.le_succ _)))


end NR15.Shear
