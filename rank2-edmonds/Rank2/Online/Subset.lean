import Rank2.Online.Sort
import Rank2.Online.Listing

/-! Finite-set subtypes. Work and output of the measured merge sort are
invariant under permutation, so it descends to the multiset quotient.
The empty guard checks the first list constructor only. -/
set_option autoImplicit false
namespace Rank2.Online
open Address
variable {I : Type} [Address I]

def sortMulti (s : Multiset I) : Run (List I) :=
  Quot.liftOn s sortRun (fun _ _ h => sortRun_perm h)

theorem sortMulti_ok (s : Multiset I) :
    (sortMulti s).val = s.sort before ∧
      (sortMulti s).work ≤ 256 * limit s.card * s.card + 24 ∧
      (sortMulti s).peak = 0 := by
  refine Quot.inductionOn s (fun l => ?_)
  obtain ⟨hp,hs,hw,_,ht⟩ := sortRun_ok l
  refine ⟨?_,hw,ht⟩
  exact (hp.trans (List.mergeSort_perm l (fun i j => decide (before i j))).symm).eq_of_pairwise'
    hs (List.pairwise_mergeSort' before l)

def emptyMulti (s : Multiset I) : Bool :=
  Quot.liftOn s List.isEmpty (fun _ _ h => List.Perm.isEmpty_eq h)

omit [Address I] in
theorem emptyMulti_eq (s : Multiset I) : emptyMulti s = true ↔ s.card=0 := by
  refine Quot.inductionOn s (fun l => ?_)
  change l.isEmpty = true ↔ l.length=0
  rw [List.isEmpty_iff,List.length_eq_zero_iff]

def orderedRun (s : Finset I) : Run (List I) := sortMulti s.val

theorem orderedRun_ok (s : Finset I) :
    (orderedRun s).val = ordered s ∧
      (orderedRun s).work ≤ 256 * limit s.card * s.card+24 ∧
      (orderedRun s).peak=0 := sortMulti_ok s.val

theorem orderedRun_mem (s : Finset I) : ∀ i ∈ (orderedRun s).val, i ∈ s :=
  fun _ hi => mem_ordered.mp ((orderedRun_ok s).1 ▸ hi)

namespace Listing

def subset (s : Finset I) : Run (List s) :=
  let r := orderedRun s
  ⟨r.val.attachWith (fun i => i ∈ s) (orderedRun_mem s),r.work+16*r.val.length+16,r.peak⟩

theorem subset_length (s : Finset I) : (subset s).val.length = s.card := by
  rw [subset,List.length_attachWith,(orderedRun_ok s).1,length_ordered]

instance finite (s : Finset I) : Listing s where
  fee := 1
  empty := emptyMulti s.val
  make _ := subset s
  test := by
    rw [emptyMulti_eq,← List.length_eq_zero_iff,subset_length]
    rfl
  sorted := by
    have e : (subset s).val.map Subtype.val = ordered s := by
      simpa only [subset,List.map_id,id_eq,(orderedRun_ok s).1] using
        List.attachWith_map_val (f:=id) (orderedRun_mem s)
    have ht := pairwise_ordered s
    rw [← e,List.pairwise_map] at ht
    exact ht
  all := by
    intro i
    simp only [subset,List.mem_attachWith,(orderedRun_ok s).1,mem_ordered,i.property]
  work := by
    rw [subset_length]
    have h := (orderedRun_ok s).2.1
    have hn : 1 ≤ limit s.card := by unfold limit;omega
    have hm := Nat.mul_le_mul_right s.card hn
    simp only [subset,(orderedRun_ok s).1,length_ordered,listCost,Nat.one_mul]
    rw [Nat.mul_succ (512*_),Nat.mul_assoc 512]
    rw [Nat.mul_assoc 256] at h
    omega
  peak := (orderedRun_ok s).2.2

end Listing
end Rank2.Online
