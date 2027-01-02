import NR15.Flag.CacheWrite

/-! A narrow call uses only the recovered index lists. The same
legal width bound accounts for duplicate fetches and the product. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Assembly.Cache
open NR53 Finset Numerical
variable {F X : Type} [Field F] [DecidableEq F]
    {ι : Type*} {T U : ι → ℝ} {m n i j k l : ℕ}
    {x : Frame F} {b : Task F} {y : X}
    (f : (X × ℕ) × ℕ → F)

variable (h : Fixed F f)
include h

theorem paid_sparse (a : ι → Frame F × X) (w : ι → ℕ)
    (u : ∀ i, 0 < cols (a i).1)
    (v : ∀ i, 0 < rows (a i).1)
    (l : ∀ i, Light (a i).1 (w i)) :
    Paid F a (fun i => sparse f (a i).1 (a i).2 (rows (a i).1))
      (fun i => setup (a i).1 + ((cols (a i).1*rows (a i).1*(w i+1):ℕ):ℝ)) := by
  let T := fun i => setup (a i).1 + ((cols (a i).1*rows (a i).1*(w i+1):ℕ):ℝ)
  let U := fun i => (cols (a i).1:ℝ) * ((w i:ℝ)+1)
  have t : Budget T := fun i => le_add_of_le_of_nonneg
    (one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr (v i)) (by simp)) (by positivity)
  have d : Budget U := fun i =>
    one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr (u i)) (by simp)
  have c : Paid F a (fun i => (compact (a i).1,(a i).2)) T :=
    (Paid.input.fst.seq ((paid_compact _ v).mono
      (fun _ => le_add_of_nonneg_right (by positivity)))).pair Paid.input.snd
  let n := fun i => rows (a i).1
  refine c.seq (Paid.loop (n:=n) (s:=fun i => sparse f (a i).1 (a i).2) t d 1 ?_
    (Fixed.var.fst.fst.fst.paid _ t) ((Fixed.lit 0).empty.empty.paid _ t) ?_)
  · intro i
    simp only [Nat.cast_one,one_mul]
    apply le_trans _ (le_add_of_nonneg_left (show 0 ≤ setup (a i).1 by unfold setup; positivity))
    unfold n U; push_cast; exact le_of_eq (by ring)

  have r := Fixed.var (F:=F) (X:=((Short.Input F × X) × ℕ) × Grid F)
  have p := r.fst.fst
  have z := (p.fst.fst.snd.pair p.snd).pair
    ((p.fst.snd.snd.snd.snd.snd.get r.fst.snd).pair r.snd)
  apply (z.paid _ (fun i => d _)).seq (paid_write f h (fun i => d _) (fun i => u _) _)
  intro i
  have b := (l i.1).names i.2.isLt
  change ((Short.ids (compact (a i.1).1) i.2.val).1:ℝ) * cols (a i.1).1 ≤ U i.1
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr b).trans
    (le_add_of_nonneg_right zero_le_one)) (Nat.cast_nonneg _)

end NR15.Flag.Assembly.Cache
