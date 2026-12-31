import Rank2.OnlineBatch.Issue

/-! Compute the consecutive batches using one bounded scan per block.
The proof of distinctness is erased. -/
set_option autoImplicit false
namespace Rank2.Online.Batch
open Large
variable {m h k : ℕ} {B : Type}

def region (test : Fin m → Bool) : (k : ℕ) → k ≤ m → Run (List (Fin m))
  | 0,_ => .step [] 8
  | k+1,h =>
    let t := region test k (by omega)
    let i : Fin m := ⟨k,h⟩
    .step (if test i then i :: t.val else t.val) (t.work+32)

theorem region_ok (test : Fin m → Bool) (k : ℕ) (h : k ≤ m) :
    let r := region test k h
    r.val.Nodup ∧ r.work=32*k+8 ∧ ∀ i, i ∈ r.val ↔ i.val<k ∧ test i = true := by
  induction k with
  | zero => simp [region,Run.step]
  | succ k ih =>
    obtain ⟨hn,hw,he⟩ := ih (by omega)
    let i : Fin m := ⟨k,h⟩
    have hu : i ∉ (region test k (by omega)).val := by simp [he,i]
    by_cases ht : test i = true
    · refine ⟨?_,?_,?_⟩
      · simp only [region,Run.step,← show i=⟨k,h⟩ from rfl,ht,ite_true]
        exact List.nodup_cons.mpr ⟨hu,hn⟩
      · simp only [region,Run.step,hw];omega
      intro j
      simp only [region,Run.step,← show i=⟨k,h⟩ from rfl,ht,ite_true,List.mem_cons,he]
      by_cases hj : j=i
      · subst j; simp [ht,show i.val=k from rfl]
      have hv : j.val ≠ k := fun e => hj (Fin.ext e)
      rw [or_iff_right hj,show j.val < k ↔ j.val < k+1 by omega]
    have hj : ∀ j : Fin m, test j = true → j.val ≠ k :=
      fun j ht' e => ht ((show j=i from Fin.ext e) ▸ ht')
    simp only [region,Run.step,← show i=⟨k,h⟩ from rfl,ite_eq_right_of_eq_false _ _ (eq_false ht),hn,hw,he]
    refine ⟨trivial,by omega,?_⟩
    intro j
    by_cases ht' : test j=true
    · specialize hj j ht'
      rw [show j.val < k ↔ j.val < k+1 by omega]
    simp [ht']

/-- Include the auxiliary ordinal lists for a batch. Two copies of
the line range and the short coordinate sets may be attached or
combined as a disjoint sum at the call site. Charge these again
even when the active subset is empty. -/
def sectionRun (test : Fin m → Bool) : Run (Finset (Fin m)) :=
  let t := region test m le_rfl
  .step ⟨t.val,(region_ok test m le_rfl).1⟩ (t.work+16+896*(m+1))

theorem section_mem (test : Fin m → Bool) (i : Fin m) :
    i ∈ (sectionRun test).val ↔ test i = true := by
  change i ∈ (region test m le_rfl).val ↔ _
  rw [(region_ok test m le_rfl).2.2,and_iff_right i.isLt]

theorem section_cost (test : Fin m → Bool) :
    (sectionRun test).work ≤ listCost 1 m := by
  have hh := Nat.mul_le_mul_right (m+1) (show 2 ≤ limit m by unfold limit;omega)
  simp only [sectionRun,Run.step,(region_ok test m le_rfl).2.1,listCost,Nat.mul_assoc 512]
  omega

structure BlocksEC (z : Batches m B h) where
  block : B → Run (Finset (Fin m))
  value : ∀ j, (block j).val = z.block j
  work : ∀ j, (block j).work ≤ listCost 1 m
  peak : ∀ j, (block j).peak=0
  owner : Fin m → B
  exact : owner = z.owner

def consecutive (hh : 0<h) (hm : m ≤ k*h) : BlocksEC (Batches.consecutive hh hm) where
  block j := sectionRun fun i => decide (i.val/h = j.val)
  value j := by ext i; simp [section_mem,Batches.consecutive]
  work _ := section_cost _
  peak _ := rfl
  owner i := ⟨i.val/h,(Nat.div_lt_iff_lt_mul hh).mpr (i.isLt.trans_le hm)⟩
  exact := rfl

end Rank2.Online.Batch
