import Rank2.OnlineBatch.Replicate
import Rank2.OnlineBatch.Prefix

/-! Initial mask dictionaries. A fresh immutable empty map may be
shared by every level. Both maps are paid by the initial tables, and
every layer descriptor is paid by the corresponding copy. -/
set_option autoImplicit false
namespace Rank2.Online.Batch
open Large Listing
variable {B I J : Type} [Fintype I] [Fintype J] [Fintype B]
    {m d q s n : ℕ} {C U : Type} [Fintype C] [Fintype U] [Address I] [Address J]
    [Address C] [Address U] [Address B] [DecidableEq I] [DecidableEq J] [DecidableEq B]

def replicateBook (d : Slots B (Finset (Line m))) : (q : ℕ) → Run (Book B m q)
  | 0 => .step .nil 8
  | q+1 =>
    let r := replicateBook d q
    .step (.cons d r.val) (r.work+32)

omit [Address B] [DecidableEq B] in
theorem replicateBook_ok (z : Slots B (Finset (Line m))) (q : ℕ) :
    pages (replicateBook z q).val = Series.replicate (Slots.view id z) q ∧
      (replicateBook z q).work=32*q+8 ∧ (replicateBook z q).peak=0 := by
  induction q with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ q ih =>
    refine ⟨?_,?_,rfl⟩
    · change Series.cons _ (pages (replicateBook z q).val) = _
      rw [ih.1];rfl
    · change (replicateBook z q).work+32=_
      omega

omit [Address B] [DecidableEq B] in
theorem replicateBook_work (z : Slots B (Finset (Line m))) (q : ℕ) :
    (replicateBook z q).work ≤ listCost 1 q := by
  rw [(replicateBook_ok z q).2.1]
  have ht := Nat.mul_le_mul_right (q+1) (show 1 ≤ limit q by unfold limit;omega)
  rw [listCost,Nat.one_mul,Nat.mul_assoc]
  omega

omit [Address I] [Address J] [Address B] [DecidableEq B] [DecidableEq I] [DecidableEq J] in
theorem blank_time (m s q : ℕ) (I J B : Type) [Fintype I] [Fintype J] [Fintype B] :
    AtLeast (Trial.History.blank m s q I J B) (Fintype.card B+q) := by
  rw [Trial.History.blank,Layers.prepare,Bank.start]
  refine AtLeast.weaken
    (AtLeast.pair (AtLeast.seq (AtLeast.none _) (AtLeast.seq (AtLeast.none _) (AtLeast.tab _)))
      (AtLeast.seq (AtLeast.none _)
        (AtLeast.seq (AtLeast.none _) (copies_time _ _ _ _ _)))) ?_
  omega

omit [Fintype U] [Address C] [Address U] in
theorem names_time (P : Trial.Program d m s q n I J C U B) (v : Trial.View m I J C U) :
    AtLeast (Trial.History.beginAt P v).finish (Fintype.card B+q) := by
  rw [Trial.History.beginAt,Flow.pre]
  exact Toll.prefix (Toll.exec () (blank_time _ _ _ _ _ _))

end Rank2.Online.Batch
