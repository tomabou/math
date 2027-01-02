import NR53.PinQueueRunCost
import NR53.UncutResetWalk

/-! Deleting archived matrices preserves the original extraction. Head indices and stored scalars remain unchanged. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys.Reader.Collect.Splitter
open Roll Finset Rapid PriorityTree PriorityTree.Index
open Front
open scoped Classical
open Front.Pile NR53.Phys.Uncut
variable {F : Type} [Field F] {n i j q k H d : ℕ} {z w : Layer F}
  {s t : Finset ℕ} {r : Row} {R : PriorityTree.Index.Table} {ι : Type*} {X : Type}

theorem strip_kids (z : Layer F) :
    kids (stripLayer z) = stripLayer (kids z) := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  funext i
  change (if i < z.1.1.1 then if area z (pivot z) i then Pile.pop (thinPile (z.2.2 i))
    else blankPile F else blankPile F) = _
  simp only [kids,stripLayer,tab]
  split_ifs <;> rfl

theorem strip_original (z : Layer F) (e : ℕ) (b : Replace.Packet F) :
    Collect.walk e (stripLayer z) b = Collect.walk e z b := by
  induction e generalizing z b with
  | zero => rfl
  | succ e ih =>
    cases q : pending z with
    | false => rw [Collect.done (show pending (stripLayer z) = false from q),Collect.done q];rfl
    | true =>
      rw [Collect.step (show pending (stripLayer z) = true from q),Collect.step q]
      simp only [strip_kids,strip_tail,ih]
      rfl

theorem strip_extract (z : Layer F) : Collect.extract (stripLayer z) = Collect.extract z :=
  congrArg Prod.fst (strip_original z _ _)

end NR53.Phys.Reader.Collect.Splitter
