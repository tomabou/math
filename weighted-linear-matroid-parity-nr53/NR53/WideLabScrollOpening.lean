import NR53.WideLabScrollFan

/-! Unpacked metadata require one primitive write per printed frame, even inside a run. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys.Reader.Collect.Splitter.Scroll
open Roll Finset Rapid PriorityTree PriorityTree.Index
open Front
open scoped Classical
open Front.Pile NR53.Phys.Uncut
variable {F : Type} [Field F] {n i j q k H d : ℕ} {z w : Layer F}
  {s t : Finset ℕ} {r : Row} {R : PriorityTree.Index.Table} {ι : Type*} {X : Type}
  {v : View F} {A : X → View F} {J : X → ℕ} {B : X → PriorityTree.Index.Table} {T : ι → ℝ}
  {b c y : Replace.Packet F} {e : ℕ} {u : Cursor F}

variable [DecidableEq F]

theorem full (g : Good z.1.1.1 z) :
    (job (stripLayer z)).1 = page (Collect.extract z) ∧
    (job (stripLayer z)).2 + initFee (stripLayer z) ≤ 2*readerFee z + (Collect.extract z).1 := by
  have a := trace g (begins g) (Collect.start z) (Nat.lt_succ_self _)
  rw [job,short_initial]
  refine ⟨a.1,?_⟩
  have h : (read (Roll.depth z+1) (short (initial z)) (startPage z.1.1.1)).2 + 0 ≤
      (24*eventCount z+3)*rate (firstView z) + (Collect.extract z).1 := a.2
  rw [show initFee (stripLayer z) = initFee z from rfl,initFee,readerFee]
  change (↑(read (Roll.depth z+1) (short (initial z)) (startPage z.1.1.1)).2 : ℝ) + _ ≤ _
  exact_mod_cast (show (read (Roll.depth z+1) (short (initial z)) (startPage z.1.1.1)).2 +
      bill (firstView z) z.1.1.1 ≤
      2*((z.1.1.1+12*eventCount z+4)*rate (firstView z)) + (Collect.extract z).1 from by
    unfold bill
    nlinarith)

theorem opening (a : ι → Layer F) (g : ∀ i, Good (a i).1.1.1 (a i)) :
    Paid F (fun i => stripLayer (a i)) (fun i => page (Collect.extract (a i)))
      (fun i => 2*readerFee (a i)+(Collect.extract (a i)).1) :=
  ((paid_job.pull (fun i => stripLayer (a i))).mono
    (fun i => (full (g i)).2)).congr (fun i => (full (g i)).1)

end NR53.Phys.Reader.Collect.Splitter.Scroll
