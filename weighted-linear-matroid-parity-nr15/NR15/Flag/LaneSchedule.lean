import NR15.Flag.LaneJobs

/-! The schedule provides a bound for building the event tables
as well as computing all increments, with no work proportional to
the depth times the product area. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Lane
open NR53 NR15.Run Roster Finset
variable {F : Type} [Field F] [DecidableEq F]
    {m n i j k l t a b L : ℕ}

open Assembly.Cache Assembly
variable {δ : ℝ} {ι : Type*}

theorem paid_tasks (d : 0 < δ) (z : ι → Batch F) (n M r : ι → ℕ)
    (S : ι → Finset Cell) (A B : ι → ℕ → ℕ) (p : ι → Cell → ℕ)
    (s : ∀ j, Schedule (layout (tasks (z j))) (n j) (M j) (r j) (S j) (A j) (B j) (p j)) :
    Paid F z (tasks ∘ z)
      (fun j => Assembly.total δ (n j) (M j) (r j) (S j) (A j) (B j) (p j)) := by
  let T := fun j => Assembly.total δ (n j) (M j) (r j) (S j) (A j) (B j) (p j)
  let m := fun j => (z j).1
  let U := fun j i => fee δ ((layout (tasks (z j))).2 i)
    (n j) (Assembly.count (S j) i) (8*visits (S j) (p j) i)
  have ht : Budget T := fun _ => le_add_of_nonneg_right (by positivity)
  have hu : ∀ j i, i < m j → 1 ≤ U j i :=
    fun j i h => ((s j).plan h).budget δ
  have c := Fixed.var.fst.paid (F:=F) z ht
  refine c.pair ?_
  refine Paid.sumTab (n:=m) (U:=U) (f:=fun j i => request ((z j).2 i)) ht hu
    1 (fun j => by rw [Nat.cast_one,one_mul]; exact (s j).sum d.le) c
    ((show Fixed F (blank (F:=F)) by circuit).paid z ht) ?_

  let v := fun j : Tick m => (z j.1,j.2.val)
  have a := Fixed.var (F:=F) (X:=Batch F × ℕ)
  have b : Budget (fun j : Tick m => U j.1 j.2.val) :=
    fun j => hu j.1 j.2.val j.2.isLt
  apply ((a.fst.snd.get a.snd).paid v b).seq (paid_request b ?_ ?_)
  · intro i
    have h := ((s i.1).plan i.2.isLt).yPos
    rw [at_job (z:=z i.1) i.2.isLt] at h
    exact h
  intro i
  have h := ((s i.1).plan i.2.isLt).init δ
  change setup (problem ((z i.1).2 i.2.val)).1 ≤ _
  rw [← at_job (z:=z i.1) i.2.isLt]
  exact h

theorem paid_output (d : 0 < δ) (z : ι → Batch F) (n M r : ι → ℕ)
    (S : ι → Finset Cell) (A B : ι → ℕ → ℕ) (p : ι → Cell → ℕ)
    (s : ∀ j, Schedule (layout (tasks (z j))) (n j) (M j) (r j) (S j) (A j) (B j) (p j)) :
    Paid F z (Lane.output ∘ z)
      (fun j => Assembly.total δ (n j) (M j) (r j) (S j) (A j) (B j) (p j)) :=
  (paid_tasks d z n M r S A B p s).seq
    (paid_answer read fixed_read d (tasks ∘ z) n M r S A B p s)

end NR15.Flag.Lane
