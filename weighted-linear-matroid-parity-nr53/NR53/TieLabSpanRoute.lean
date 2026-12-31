import NR53.TieLabSpanPack

/-! The new cell towers count the stored positive lengths after projection and ordering. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Restart.BySpan
open Finset Front Phys Refill
open Phys.Reader.Collect
variable {F : Type} [Field F] [DecidableEq F] {i j q : ℕ}
open Phys.Reader.Collect.ByOwner Rescan.Renew

theorem reload_flags (x : Refill.File F) (i q : ℕ) :
    Repair.length (x.cell i q).2.2 =
      ∑ o ∈ range q, if (x.flags o).2.2.2.2 i then (x.flags o).2.2.2.1.toNat else 0 := by
  induction q with
  | zero => simp [File.cell,scan,File.seed,blankPile,Repair.length]
  | succ q ih =>
    rw [sum_range_succ]
    change Repair.length (x.write i q (x.cell i q)).2.2 = _
    cases h : (x.flags q).2.2.2.2 i <;> simp [File.write,h,Repair.length_add,ih,add_comm]

theorem tower_spanAt (y : Package F) (l : i < y.1.width) :
    Repair.length ((convert y).1.2 i) = spanAt y.1.tape i := by
  change Repair.length (y.1.towers i) = _
  rw [File.towers,tab_in _ _ l,File.line,tab_in _ _ l]
  exact reload_flags y.1 i y.1.count

theorem renamed_spanAt (x : Shrink F) (l : i < x.width) :
    spanAt x.archive i = spanAt x.2.2 (x.label i) := by
  unfold spanAt partialSpan
  refine sum_congr rfl (fun o h => ?_)
  have u : o < x.count := mem_range.mp h
  simp only [Shrink.archive,tab_in _ _ u,Shrink.note,tab_in _ _ l]

end NR53.Branched.Restart.BySpan
