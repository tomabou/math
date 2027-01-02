import NR53.MassDebit

/-! The lower end of an upper period may contain broad virtual leaves with no
previous card.  At such a leaf a change of pivot with unchanged row support
need not be preferred.  During opening the leaf cannot be split further, so
omit its entire score from the cold potential.  This pays the last transfer
without changing either the bound on the number of transfers or the code. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Held.Online.Flex.Mass.Leaf
open Finset Sweep
open Windows.Pending (span)
variable {F X : Type} [Field F] [DecidableEq F]
  {n m k i j h r s t w l : ℕ} {B A : Grid F}
  {b o : Bool} {z y : Frame F} {v : F} {q : Command F}
  {p u : Mem ℕ} {g f e : Mem Bool}
open Classical
variable {o₁ o₂ : Mem Bool} {S T : Finset ℕ}

/-- The ordinary nested-pivot condition, required at nonflat children. -/
def Pivot (n m : ℕ) (p u : Mem ℕ) (f : Mem Bool) :=
  ∀ i, f i ≠ true → i ∈ reps n p → Large n p i → (∀ j < m, u j = u i → p j = i) →
    i = u i ∨ i < m ∧ m ≤ u i

def credit (n m : ℕ) (p : Mem ℕ) (f : Mem Bool) (i : ℕ) :=
  if f i then 0 else score n m p i

theorem cap : credit n m p f i ≤ score n m p i := by unfold credit;split <;> omega

theorem narrow :
    ∑ i ∈ kids n p u r, credit n m p f i = ∑ i ∈ broad n p u r, credit n m p f i := by
  unfold broad
  rw [sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases e : Large n p i <;> simp [credit,score,e]

section
variable (a : Crossing n m p u)
include a

theorem contained (e : i ∈ kids n p u r) : rows n m p i ⊆ rows n m u r := by
  intro j y
  obtain ⟨l,t,q⟩ := row_mem.mp y
  exact row_mem.mpr ⟨l,by rw [← a.refines j l,t,(kid_iff.mp e).2.2],q⟩

theorem same_rows (_e : i ∈ kids n p u r) (l : rows n m p i = rows n m u r) :
    ∀ j < m, u j = r → p j = i := by
  intro j t y
  have c : j ∈ rows n m u r := row_mem.mpr ⟨t.trans_le a.size,y,t⟩
  rw [← l] at c
  exact (row_mem.mp c).2.1

theorem one_gain (π : Pivot n m p u f) (m₀ : f i ≠ true) (l : i ∈ broad n p u r) (g : ¬ Retains n m p u r) :
    score n m p i + 1 ≤ score n m u r := by
  obtain ⟨k,h,t,y⟩ := broad_iff.mp l
  have e := show Large n u r by rw [← t];exact (large_congr (a.coarse.fixed i k)).mpr (a.refines.large k y)
  rw [score,ite_eq_left y,score,ite_eq_left e]
  have c := contained a (mem_filter.mp l).1
  have d := positive a.size a.marked (rep_iff.mpr ⟨k,h⟩) y
  by_cases v : rows n m p i = rows n m u r
  · have z := same_rows a (mem_filter.mp l).1 v
    have w := π i m₀ (rep_iff.mpr ⟨k,h⟩) y (by rwa [t])
    rw [t] at w
    rcases w with b|⟨m₁,m₂⟩
    · subst i;exact (g ⟨h,y,z⟩).elim
    have j : base n m p i = base n m u r := by rw [base,base,v]
    rw [reserve,reserve,ite_eq_left m₁,ite_eq_right (not_lt.mpr m₂)]
    omega
  have w := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨c,v⟩)
  have b := reserve_bounds m i
  have f := reserve_bounds m r
  unfold base at *
  omega

theorem kept (r₀ : r ∈ reps n u) (l : Retains n m p u r) : broad n p u r = {r} := by
  ext k
  rw [mem_singleton]
  constructor
  · intro e
    obtain ⟨v,s,x,y⟩ := broad_iff.mp e
    exact s.symm.trans (l.unique a.size a.refines a.marked v x y)
  intro h
  subst k
  exact broad_iff.mpr ⟨(rep_iff.mp r₀).1,l.1,(rep_iff.mp r₀).2,l.2.1⟩

theorem no_large (d : ¬Large n u r) : broad n p u r = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro i h
  obtain ⟨k,_,y,f⟩ := broad_iff.mp h
  have q := (large_congr (a.coarse.fixed i k)).mpr (a.refines.large k f)
  exact d (y ▸ q)

theorem retained_score (r₀ : r ∈ reps n u) (l : Retains n m p u r) :
    score n m p r = score n m u r := by
  have d := (a.refines.row_eq a.size (rep_iff.mp r₀).2).mpr l.2.2
  have b := a.refines.large (rep_iff.mp r₀).1 l.2.1
  rw [score,ite_eq_left l.2.1,score,ite_eq_left b,base,base,d]

theorem many_gain (h : 2 ≤ (broad n p u r).card) (v : Large n u r) :
    (∑ i ∈ broad n p u r, score n m p i) + (broad n p u r).card ≤ score n m u r := by
  have q := children_bound (r:=r) a
  have l := reserve_bounds m r
  rw [score,ite_eq_left v]
  omega

theorem gain (π : Pivot n m p u f) (w : Wooded n m u) (r₀ : r ∈ reps n u) :
    (∑ i ∈ kids n p u r, credit n m p f i) + levy n m p u r ≤ score n m u r := by
  rw [narrow,levy]
  by_cases h : Large n u r
  · by_cases v : Retains n m p u r
    · rw [ite_eq_right (fun d => d.2 v),kept a r₀ v,sum_singleton,← retained_score a r₀ v]
      exact cap
    rw [ite_eq_left ⟨h,v⟩]
    by_cases j : 2 ≤ (broad n p u r).card
    · rw [max_eq_right (by omega)]
      exact (Nat.add_le_add_right (sum_le_sum fun _ _ => cap) _).trans (many_gain a j h)
    have s := positive a.size w r₀ h
    have t := reserve_bounds m r
    have d : 1 ≤ score n m u r := by rw [score,ite_eq_left h];omega
    by_cases y : (broad n p u r).card = 0
    · rw [card_eq_zero.mp y,card_empty,sum_empty]
      exact d
    obtain ⟨k,l⟩ := card_eq_one.mp (by omega : (broad n p u r).card = 1)
    have b : k ∈ broad n p u r := by rw [l];exact mem_singleton_self _
    rw [l,sum_singleton,card_singleton,max_self,credit]
    split
    · exact d
    exact one_gain a π ‹_› b v
  rw [ite_eq_right (fun d => h d.1),no_large a h,sum_empty]
  exact Nat.zero_le _

end

end NR53.Held.Online.Flex.Mass.Leaf
