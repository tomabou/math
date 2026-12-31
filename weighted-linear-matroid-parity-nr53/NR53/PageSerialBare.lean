import NR53.PageSparseBare

/-! One more use of the grouped heavy ordering pass. Its final ordering is the full original ordering. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Postorder.Split.Pages.Compressed
open Finset Phys.Bands Front Heavy.Group
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ} {δ : ℝ}

theorem paid_last (q : ι → Ranking F) (p₀ : ∀ i, ProperRanks (q i)) :
    Paid F q (fun i => (ranking (q i) (q i).2.2.1).2.1) (fun i => rankBill (q i)) := by
  let n := fun i => (q i).2.2.1
  let h := fun i => rankUnit (q i).1
  have v : Budget h := fun _ => unit_budget _
  have r (i) : h i ≤ rankBill (q i) :=
    le_mul_of_one_le_left (v.nonneg _) (le_add_of_nonneg_left (by positivity))
  have b := v.grow r
  have u := Fixed.var (F:=F) (X:=Ranking F)
  have d (i) := (unit_width _).trans (r i)
  have l := ((Fixed.num 2).empty.paid q b).pair
    ((u.fst.fst.snd.fst.fst.payTab (.num 0) Fixed.right q b d).pair ((Fixed.int 0).empty.empty.paid q b))
  suffices Paid F q (fun i => ranking (q i) (n i)) (fun i => rankBill (q i)) from this.snd.fst
  refine Paid.loop (s:=fun i => ranking (q i)) (n:=n) b v 1 ?_
    (u.snd.snd.fst.paid q b) l (paid_rank_step _ ?_)
  · intro i
    rw [Nat.cast_one,one_mul]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (v.nonneg _)
  intro j
  exact ((p₀ j.1).blocks _ j.2.isLt).bound

theorem priority_final (z : Ranking F) (h : ProperRanks z) :
    (ranking z z.2.2.1).2.1 = (Heavy.run z.1.rankInput).2.1 := by
  have e := h.priorities le_rfl
  rw [h.exact.last,h.last] at e
  exact congrArg Prod.snd e

theorem paid_final_order (q : ι → Ranking F) (p₀ : ∀ i, ProperRanks (q i)) :
    Paid F q (fun i => (Heavy.run (q i).1.rankInput).2.1) (fun i => rankBill (q i)) :=
  (paid_last q p₀).congr (fun i => priority_final _ (p₀ i))

/-! The original priority array is computable from the bare job and the visible row mask. -/
theorem paid_order (e : 0 < δ) (a : ι → Operand F) (Z : ∀ i, List (Fin (a i).2.width))
    (w : ∀ i, ValidInput (a i).1 (a i).2 (Z i)) (k : ι → ℕ) :
    Paid F (fun i => thin (a i)) (fun i => (Heavy.run (a i).2.rankInput).2.1)
      (fun i => archiveBill δ (a i) (Z i).length (k i)) := by
  let B := fun i => archiveBill δ (a i) (Z i).length (k i)
  have h := fun i => (fit_bill (w i) e (k i)).1
  have g₁ (i) : 0 ≤ planBill δ (a i).2 (rowSet (a i).2.width (a i).1).card (Z i).length :=
    (zero_le_one.trans (row_budget ..)).trans (plan_bounds (w i) e).1
  have g₂ (i) : 0 ≤ finalBill δ (a i).2 (rowSet (a i).2.width (a i).1).card (Z i).length := by
    apply le_trans _ (package (w i) e).2.2
    exact zero_le_one.trans (bill_budget ..)
  have t := (paid_layout e a Z w).mono (U:=B) (fun i =>
    (le_add_of_nonneg_right (g₂ i)).trans (h i))
  exact t.fst.seq ((paid_final_order (fun i => bareRank (ranks (a i).1 (a i).2))
    (fun i => bare_ranks _ (ranking_valid (w i)))).mono (fun i =>
      (package (w i) e).2.1.trans ((le_add_of_nonneg_left (g₁ i)).trans (h i))))

end NR53.Postorder.Split.Pages.Compressed
