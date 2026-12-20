import LDMI.Interval

/-! Amortisation across *all* internal searches in one regeneration.
The number of maximal old sets can change. The number of new labels
never goes down. A release pays for resetting the tie flag. -/
open Finset
namespace LDMI
variable {V K W : Type*} [DecidableEq V] [Fintype V] [Field K] [Field W]
  [LinearOrder W] [IsStrictOrderedRing W] {I : Problem V K W} {r R : State V K W}
  {U : V → Menu V} {t T : Wood V} {J : Finset V} {h : V} {k n : ℕ}
  {A B : Stop I (.inner h)}
set_option linter.unusedSectionVars false

def PendingCost (r : State V K W) (J : Finset V) (k : ℕ) :=
  3 * J.card + 2 * (Fintype.card V - (r.d.cuts \ J).card) + k

def Allowance (I : Problem V K W) (r : State V K W) (U : V → Menu V) (h : V) (k : ℕ) :=
  k = 2 ∨ ∃ A : Stop I (.inner h), r = A.next ∧ U = A.t.guide ∧ Seeded I A.r h ∧
    ∃ b : Bool, (b → ∃ D, Plateau D A) ∧ k = if b then 0 else 1

theorem Stages.cost (p : Stages I (.inner h) r t R T) (J : Finset V) (k : ℕ) :
    PendingCost R J k ≤ PendingCost r J k := by
  have g : r.d.cuts \ J ⊆ R.d.cuts \ J :=
    fun i hi => mem_sdiff.mpr ⟨p.more (mem_sdiff.mp hi).1,(mem_sdiff.mp hi).2⟩
  have := card_le_card g
  unfold PendingCost
  omega

theorem Stages.diff (p : Stages I (.inner h) r t R T) (m : J ⊆ r.d.cuts) :
    (R.d.cuts \ J).card + (r.d.below h).card = (r.d.cuts \ J).card + (R.d.below h).card := by
  have e := congrArg Finset.card p.elsewhere
  rw [card_sdiff_of_subset (R.d.below_sub h),card_sdiff_of_subset (r.d.below_sub h)] at e
  rw [card_sdiff_of_subset m,card_sdiff_of_subset (m.trans p.more)]
  have := card_le_card (R.d.below_sub h)
  have := card_le_card (r.d.below_sub h)
  have := card_le_card m
  have := card_le_card p.more
  omega

theorem Allowance.again (l : Allowance I r U h k) (a : During I r J U h)
    (m : Leads r U B) (p : Stages I (.inner h) r t B.r B.t)
    (seed : Seeded I B.r h) :
    ∃ k', Allowance I B.next B.t.guide h k' ∧ PendingCost B.next J k' < PendingCost r J k := by
  have c := p.cost J k
  rcases l with rfl|⟨A,rfl,rfl,s,b,prev,rfl⟩
  · refine ⟨1,.inr ⟨B,rfl,rfl,seed,false,by simp,rfl⟩,?_⟩
    change PendingCost B.r J 1 < _
    unfold PendingCost at *
    omega
  have g : Follows A B := m
  refine ⟨_,.inr ⟨B,rfl,rfl,seed,decide (A.potential = B.potential),
    fun e => ⟨A,g,of_decide_eq_true e⟩,rfl⟩,?_⟩
  have d : (B.r.d.cuts \ J).card + (A.r.d.below h).card =
      (A.r.d.cuts \ J).card + (B.r.d.below h).card := p.diff a.sub
  have u : b → A.potential < B.potential := by
    intro e
    obtain ⟨D,q⟩ := prev e
    have l := q.next.advance g
    rwa [q.eq] at l
  have v := g.increase
  have hi := card_le_univ (B.r.d.cuts \ J)
  change PendingCost B.r J _ < PendingCost A.r J _
  simp only [PendingCost,decide_eq_true_eq,A.covered s,B.covered seed] at u v ⊢
  split_ifs <;> grind

theorem Updated.release_cost (a : Updated I r J U h) (k : ℕ) :
    PendingCost (r.expand I.f h) (J.erase h) 2 < PendingCost r J k := by
  have e := card_erase_lt_of_mem a.now
  unfold PendingCost
  rw [a.remaining]
  omega

end LDMI
