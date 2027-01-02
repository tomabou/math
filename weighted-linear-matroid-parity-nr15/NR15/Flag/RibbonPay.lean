import NR15.Flag.RibbonFees

/-! Whole numerical cost of the white batch, including
assembly of the compressed masked table. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Pale.Slip
open NR53 NR15.Run NR15.Tier NR53.Phys.Bands
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {ι : Type} {T : ι → ℝ}
    {X : Type} {t : X → Ticket F} {y : X → ArrayIn F}
    {i j : X → ℕ}



open NR15.Flag.Numerical NR15.Root.DNS Bundle Finset


variable {a : ι → ArrayIn F}
    (u : Budget T) (h : ∀ i, (weight (a i):ℝ) ≤ T i)

include u h

theorem paid_project : Paid F a (project ∘ a) T := by
  let W := fun i => (Batch.widthOf (draft (a i)):ℝ)
  let r := fun i => total (a i).1
  have v : Budget W := fun i => by unfold W; exact_mod_cast Batch.pos _
  have c : ∀ i, (Counter.width (a i).2.1:ℝ) ≤ T i := by
    intro i
    refine le_trans ?_ (h i)
    apply Nat.cast_le.mpr
    change Counter.width (Batch.handle (draft (a i))) ≤ Batch.tally (draft (a i))
    unfold Batch.tally;omega
  have y : Paid F a (align ∘ a) T := Paid.input.pair
    (((Fixed.var.snd.fst).paid a u).seq (Counter.paid_ready u c))
  have m : ∀ i, (r i:ℝ) * W i ≤ 3 * T i := by
    intro i
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (h i) (by norm_num : (0:ℝ) ≤ 3))
    change ((3 * Batch.pairs (draft (a i)) : ℕ):ℝ) * (Batch.widthOf (draft (a i)):ℝ) ≤ _
    rw [Nat.cast_mul,Nat.cast_ofNat,mul_assoc,← Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.le_add_left _ _)) (by norm_num)
  have f : Paid F (align ∘ a) (contacts ∘ align ∘ a) T := by
    refine Paid.tabulate (n:=r) (f:=fun i j => filtered (align (a i),j)) u v 3 m
      ((show Fixed F (fun x : Segment F => total x.1.1) by circuit).paid _ u)
      ((Fixed.lit 0).empty.paid _ u) ?_
    exact paid_filtered (fun i => v _) (fun _ => le_rfl)
  exact Paid.input.fst.pair (Paid.input.snd.fst.pair ((y.seq f).pair Paid.input.snd.snd.snd))

theorem paid_draft : Paid F a (draft ∘ a) T := by
  apply (paid_project u h).seq
  apply paid_plan u
  intro i
  refine le_trans ?_ (h i)
  apply Nat.cast_le.mpr
  change Batch.pairs (draft (a i)) ≤ Batch.tally (draft (a i))
  unfold Batch.tally Batch.width
  omega

theorem paid_issue : Paid F a (issue ∘ a) T :=
  (paid_draft u h).seq (Batch.paid u h)

end NR15.Flag.Ordered.Pale.Slip

