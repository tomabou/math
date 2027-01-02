import NR15.Tier.NaSpread
import NR15.Tier.ZfAppend
import NR53.TieLabMidTrialNew
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Reel
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Filtered NR15.Log
open Branched Branched.Refill Postorder Postorder.Split Contacts.Remap
open NR53.Repair.Actual.Middle.Transit
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n m k l b t r a d o j : ℕ} [NeZero n]
  {i : Fin n} {e : Fin m ↪ Fin n} {c : Postorder.Split.Table}
  {κ κ' : Replace.Packet F} {μ : Fin n → Prop}
  {u : Moves F} {z : Log.Book F} {p : Mem ℕ} {x : Grid F}
  {A B G : Matrix (Fin n) (Fin n) F}
  {ι : Type*} {T : ι → ℝ} {Q : ι → ℕ}


def Lives (e : Fin m ↪ Fin n) (κ : Replace.Packet F) (b t : ℕ) :=
  ∀ o, b ≤ o → o < b+t → ∀ i, Old.delta n κ o i ≠ 0 → i ∈ Set.range e

theorem inside_delta (v : Forest.Block (Old.area n κ k) (step n κ k))
    (w : Old.delta n κ k i ≠ 0) : i ∈ Old.area n κ k := by
  apply (v i (Old.pin n κ k) ?_).1
  rw [step,changeAt,add_sub_cancel_left,Matrix.vecMulVec_apply]
  simpa using w

theorem Lives.bound (h : Lives e κ b t) (a : b ≤ o) (f : o+l ≤ b+t)
    (w : rolls n κ o l i ≠ 0) : i ∈ Set.range e := by
  by_contra q
  apply w
  exact sum_eq_zero (fun r z => Classical.byContradiction fun y =>
    q (h (o+r) (by omega) (by have := mem_range.mp z;omega) i y))

omit [NeZero n] in
theorem count_slots (g : Mem F) (r : ∀ i : Fin n, g i.val ≠ 0 → i ∈ Set.range e) :
    (∑ i ∈ range n, if g i ≠ 0 then 1 else 0:ℕ) ≤ m := by
  rw [← Finset.sum_filter]
  simp only [sum_const,nsmul_eq_mul,mul_one]
  apply le_trans (b:=(Finset.univ.image (fun i => (e i).val)).card)
  · apply card_le_card
    intro i h
    have z := mem_filter.mp h
    obtain ⟨u,d⟩ := r ⟨i,mem_range.mp z.1⟩ z.2
    exact mem_image.mpr ⟨u,mem_univ _,congrArg Fin.val d⟩
  exact card_image_le.trans (by simp)

end NR15.Reel
