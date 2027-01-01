import LDMI.Progress

/-! Sum the comparisons slot by slot. At equality there can be neither
a deleted cut nor a new cut, even when a slot is reused. -/
open Finset
namespace LDMI
variable {V K W : Type*} [DecidableEq V] [Fintype V] [Field K] [Field W]
  [LinearOrder W] [IsStrictOrderedRing W] {I : Problem V K W} {r R : State V K W}
  {z : Site V} {x y i j k h a b u v g : V} {t T : Wood V}
  {A B : Stop I z}
set_option linter.unusedSectionVars false

namespace Stop
variable (D : Stop I z)
def slot (k : V) := if k ∈ z.labels D.r then D.score k else 0

theorem slots : D.potential = ∑ k, D.slot k := by
  unfold potential slot
  rw [← sum_filter,show univ.filter (· ∈ z.labels D.r) = z.labels D.r by ext; simp]

theorem slot_range (k : V) : -2 ≤ D.slot k ∧ D.slot k ≤ 1 := by
  unfold slot; split
  · exact D.bounds k
  decide

theorem lower : -2 * (Fintype.card V : ℤ) ≤ D.potential := by
  have h := sum_le_sum (s := univ) (fun k _ => (D.slot_range k).1)
  rw [D.slots]
  simpa [nsmul_eq_mul,mul_comm] using h

theorem upper : D.potential ≤ Fintype.card V := by
  have h := sum_le_sum (s := univ) (fun k _ => (D.slot_range k).2)
  rw [D.slots]
  simpa [nsmul_eq_mul] using h

end Stop

namespace Passage
variable (p : Passage A B r t)
include p

theorem slot_le (k : V) : A.slot k ≤ B.slot k := by
  by_cases h : k ∈ z.labels r
  · rw [Stop.slot,Stop.slot,if_pos (p.left h),if_pos (p.right h)]
    exact p.mono h
  rw [Stop.slot,Stop.slot]
  have a : (if k ∈ z.labels A.r then A.score k else 0) ≤ 0 := by
    split
    · exact (p.disappeared (by assumption) h).le
    exact le_rfl
  apply a.trans
  split
  · exact (p.born (by assumption) h).le
  exact le_rfl

theorem increase : A.potential ≤ B.potential := by
  rw [A.slots,B.slots]
  exact sum_le_sum (fun k _ => p.slot_le k)

theorem slot_eq (e : A.potential = B.potential) (k : V) : A.slot k = B.slot k := by
  rw [A.slots,B.slots] at e
  exact (sum_eq_sum_iff_of_le (fun k _ => p.slot_le k)).mp e k (mem_univ k)

theorem no_drop (e : A.potential = B.potential) : z.labels r = z.labels A.r := by
  apply Subset.antisymm p.left
  intro k hk
  by_contra n
  have g := p.slot_eq e k
  rw [Stop.slot,Stop.slot,if_pos hk] at g
  have u := p.disappeared hk n
  split at g
  · rename_i h; exact (u.trans (p.born h n)).ne g
  exact u.ne g

theorem no_new (e : A.potential = B.potential) : z.labels B.r = z.labels r := by
  apply Subset.antisymm _ p.right
  intro k hk
  by_contra n
  have q : k ∉ z.labels A.r := by rwa [← p.no_drop e]
  have g := p.slot_eq e k
  rw [Stop.slot,Stop.slot,if_neg q,if_pos hk] at g
  exact (p.born hk n).ne g

theorem first_eq (e : A.potential = B.potential) : r = A.next := by
  apply p.peel.eq
  rw [A.labels_next,p.no_drop e]

end Passage

namespace Follows
variable (f : Follows A B)
include f

theorem increase : A.potential ≤ B.potential := by
  obtain ⟨_,r,t,p,q,_⟩ := f
  exact (Passage.increase ⟨p,q⟩)

theorem level (e : A.potential = B.potential) :
    z.labels B.r = z.labels A.next ∧
      ∃ t, Stages I z A.next t B.r B.t ∧ t.seen = ∅ ∧ t.guide = A.t.guide := by
  obtain ⟨_,r,t,p,q,g,h⟩ := f
  have c : Passage A B r t := ⟨p,q⟩
  have m := c.first_eq e
  subst r; exact ⟨c.no_new e,t,q,g,h⟩

theorem score_eq (e : A.potential = B.potential) (hk : k ∈ z.labels A.r) :
    A.score k = B.score k := by
  obtain ⟨_,r,t,p,q,_⟩ := f
  have c : Passage A B r t := ⟨p,q⟩
  have m : k ∈ z.labels B.r := by rwa [c.no_new e,c.no_drop e]
  have u := c.slot_eq e k
  rwa [Stop.slot,Stop.slot,if_pos hk,if_pos m] at u

end Follows
end LDMI
