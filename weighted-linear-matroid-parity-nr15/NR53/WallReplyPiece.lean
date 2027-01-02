import NR53.WallReplyPaid
import NR53.ShellRaysTotal
import NR53.SumBoth

/-! Only the paths of selected directions need to be decoded. Their length is charged for each entry. -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace NR53.Ladder.Wall
open Finset UMP.HI UMP.HI.Reverse UMP.HI.PhaseLink UMP.HI.PhaseLink.Reduced
open UMP.HI.Face.Stair UMP.HI.Face.Stair.Layout UMP.Dictionary
open Bands Ordinary
open Ordinary.HI.Capture
variable {F X : Type} [Field F] [DecidableEq F] {i j k l : ℕ} {ι : Type*}
open UMP.Shell.Chain UMP.Shell.Chain.Probe
open Static Static.Records Static.Records.Plan Static.Join

open NR53.Shell.Scene RayBasis
namespace ReplyBook
variable (z : ReplyBook F)

def stageTime (i : ℕ) := Ratio.bill z.width + ((z.g.list (i+1)).length:ℝ)*z.rate
def stageCharge (j : Stage F) := j.1.stageTime j.2.val
def linearFee := z.g.surface.scene.time + (z.rounds * Ratio.bill z.width + (z.width:ℝ)*z.rate)

theorem thin_list (k : ℕ) : (z.g.chosen k).length ≤ (z.g.list k).length :=
  (Ratio.selected_sub _ _).length_le

theorem one_charge (i : ℕ) : 1 ≤ z.stageTime i :=
  (Ratio.budget z.width).trans
    (le_add_of_nonneg_right (mul_nonneg (by positivity) (zero_le_one.trans (rate_min z))))

theorem upfront : z.g.surface.scene.time ≤ z.linearFee :=
  le_add_of_nonneg_right (add_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (Ratio.budget _)))
    (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (rate_min _))))

theorem linear_min : Budget (linearFee (F:=F)) := fun i =>
  (minimum i.g.surface.scene).trans i.upfront

theorem stage_sum : ∑ i ∈ Finset.range z.rounds, z.stageTime i ≤ z.linearFee := by
  have h : (∑ i ∈ Finset.range z.rounds, ((z.g.list (i+1)).length:ℝ)) ≤ z.width := by
    have q : ∑ i ∈ Finset.range z.rounds, (z.g.list (i+1)).length ≤ z.width :=
      z.g.surface.request.count_rays
    exact_mod_cast q
  simp only [stageTime,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,
    nsmul_eq_mul,← Finset.sum_mul]
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right h
    (zero_le_one.trans (rate_min z)))).trans
    (le_add_of_nonneg_left (zero_le_one.trans (minimum z.g.surface.scene)))

theorem paid_piece : Paid F initial (fun j => j.1.output (j.2.val+1)) (stageCharge (F := F)) := by
  have h : Budget (stageCharge (F := F)) := fun j => one_charge j.1 j.2.val
  let x := Fixed.var (F := F) (X := Ready F × ℕ)
  have r : Paid F initial staged (stageCharge (F := F)) := by
    apply ((x.fst.snd.fst.pair (x.fst.fst.fst.get x.snd)).paid initial h).congr
    intro j
    exact Prod.ext rfl (j.1.g.surface.request.read j.2.isLt)
  have b : Paid F initial (fun j => j.1.kept (j.2.val+1)) (stageCharge (F := F)) := by
    apply r.seq
    refine (RayBasis.paid (fun j : Stage F => j.1.d.m) (fun j => j.1.g.V) item).mono ?_
    intro j
    exact (bill_mono (j.1.g.surface.scene.capacity (j.2.val+1))).trans
      (le_add_of_nonneg_right (mul_nonneg (by positivity) (zero_le_one.trans (rate_min j.1))))
  apply (Paid.input.fst.snd.snd.pair b).seq
  refine paid_answers (fun j : Stage F => j.1.t.items)
    (fun j => j.1.kept (j.2.val+1)) h (U := fun j => j.1.rate)
    (fun j => rate_min _) ?_ (fun j i hi => j.1.fees j.2.isLt (Nat.succ_pos _) hi)
  intro j
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (thin_list j.1 (j.2.val+1)))
    (zero_le_one.trans (rate_min j.1))).trans
    (le_add_of_nonneg_left (zero_le_one.trans (Ratio.budget j.1.width)))

end ReplyBook

end NR53.Ladder.Wall
