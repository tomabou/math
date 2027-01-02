import NR53.FlexCross

/-! Count by representatives, including the distinguished source. Each fine class belongs to exactly one parent and each physical row to exactly one fine class. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Held.Online.Flex.Mass
open Finset Sweep
open Windows.Pending (span)

section
variable {F X : Type} [Field F] [DecidableEq F]
  {n m k i j h r s t w l : ℕ} {B A : Grid F}
  {b o : Bool} {z y : Frame F} {d e : Offset F} {v : F} {q : Command F}
  {p u : Mem ℕ} {g : Mem Bool} {a : Ray F}
open Classical
variable {o₁ o₂ : Mem Bool} {S T : Finset ℕ}

def reps (n : ℕ) (p : Mem ℕ) := (range n).filter fun i => p i = i
def kids (n : ℕ) (p u : Mem ℕ) (r : ℕ) := (reps n p).filter fun j => u j = r
def broad (n : ℕ) (p u : Mem ℕ) (r : ℕ) := (kids n p u r).filter fun j => Large n p j

theorem rep_iff : i ∈ reps n p ↔ i < n ∧ p i = i := by simp [reps]
theorem kid_iff : i ∈ kids n p u r ↔ i < n ∧ p i = i ∧ u i = r := by
  simp [kids,rep_iff,and_assoc]
theorem broad_iff : i ∈ broad n p u r ↔ i < n ∧ p i = i ∧ u i = r ∧ Large n p i := by
  simp [broad,kid_iff,and_assoc]

theorem rep (c : Classes n p) (l : i < n) : p i ∈ reps n p :=
  rep_iff.mpr ⟨c.bound _ l,c.fixed _ l⟩

theorem bucket (S T : Finset ℕ) (f q : Mem ℕ) (e : ∀ i ∈ S, f i ∈ T) :
    ∑ r ∈ T, ∑ i ∈ S.filter (fun i => f i = r), q i = ∑ i ∈ S, q i := by
  simp only [sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun i h => by simp [e i h]

theorem regroup (c : Classes n u) (f : Mem ℕ) :
    ∑ r ∈ reps n u, ∑ i ∈ kids n p u r, f i = ∑ i ∈ reps n p, f i :=
  bucket _ _ u _ (fun _ h => rep c (rep_iff.mp h).1)

theorem all_rows (c : Classes n p) (l : m ≤ n) :
    ∑ r ∈ reps n p, (rows n m p r).card = m := by
  have e (r) : rows n m p r = (range m).filter (fun i => p i = r) := by
    ext i;rw [row_mem,mem_filter,mem_range]
    exact ⟨fun h => ⟨h.2.2,h.2.1⟩,fun h => ⟨h.1.trans_le l,h.2,h.1⟩⟩
  simpa [e] using bucket (range m) (reps n p) p (fun _ => 1)
    (fun _ h => rep c ((mem_range.mp h).trans_le l))

theorem split_rows (a : Refines n p u) (c : Classes n p) :
    ∑ i ∈ kids n p u r, (rows n m p i).card = (rows n m u r).card := by
  have e (i) (l : i ∈ kids n p u r) :
      rows n m p i = (rows n m u r).filter (fun j => p j = i) := by
    ext j
    rw [mem_filter,row_mem,row_mem]
    exact ⟨fun h => ⟨⟨h.1,by rw [← a _ h.1,h.2.1,(kid_iff.mp l).2.2],h.2.2⟩,h.2.1⟩,
      fun h => ⟨h.1.1,h.2,h.1.2.2⟩⟩
  have y := bucket (rows n m u r) (kids n p u r) p (fun _ => 1) (by
    intro j h
    obtain ⟨h,l,_⟩ := row_mem.mp h
    exact kid_iff.mpr ⟨c.bound _ h,c.fixed _ h,(a _ h).trans l⟩)
  calc
    _ = ∑ i ∈ kids n p u r, #((rows n m u r).filter (fun j => p j = i)) :=
      sum_congr rfl (fun i h => congrArg Finset.card (e i h))
    _ = _ := by simpa using y

/-! The charge of a large part is five times its row count minus four for a row pivot, or minus three for a column pivot. This detects changes of side even when no row is added. -/
def base (n m : ℕ) (p : Mem ℕ) (i : ℕ) : ℕ := 5*(rows n m p i).card
def reserve (m i : ℕ) : ℕ := if i < m then 4 else 3
def score (n m : ℕ) (p : Mem ℕ) (i : ℕ) : ℕ :=
  if Large n p i then base n m p i - reserve m i else 0

def levy (n m : ℕ) (p u : Mem ℕ) (r : ℕ) :=
  if Large n u r ∧ ¬ Retains n m p u r then max 1 (broad n p u r).card else 0

def traffic (n m : ℕ) (p u : Mem ℕ) := ∑ r ∈ reps n u, levy n m p u r

structure Nested (n m : ℕ) (p u : Mem ℕ) : Prop extends Crossing n m p u where
  pivot : ∀ i ∈ reps n p, Large n p i → (∀ j < m, u j = u i → p j = i) →
    i = u i ∨ i < m ∧ m ≤ u i

theorem reserve_bounds (m i : ℕ) : 3 ≤ reserve m i ∧ reserve m i ≤ 4 := by
  unfold reserve;split <;> decide

theorem score_le : score n m p i ≤ base n m p i := by
  unfold score;split <;> omega

theorem positive (h : m ≤ n) (w : Wooded n m p) (r : i ∈ reps n p) (l : Large n p i) :
    5 ≤ base n m p i := by
  obtain ⟨x,y⟩ := rep_iff.mp r
  obtain ⟨j,t,s⟩ := w _ x l
  have g : 0 < (rows n m p i).card :=
    card_pos.mpr ⟨j,row_mem.mpr ⟨t.trans_le h,s.trans y,t⟩⟩
  unfold base;omega

theorem exact_score (h : m ≤ n) (w : Wooded n m p) (r : i ∈ reps n p) (l : Large n p i) :
    score n m p i + reserve m i = base n m p i := by
  rw [score,ite_eq_left l]
  exact Nat.sub_add_cancel ((reserve_bounds ..).2.trans ((by decide : 4 ≤ 5).trans (positive h w r l)))

theorem joined_rows (a : Refines n p u) (c : Classes n p) :
    ∑ i ∈ kids n p u r, base n m p i = base n m u r := by
  simp only [base,← mul_sum,split_rows a c]

theorem total_rows (c : Classes n p) (l : m ≤ n) :
    ∑ r ∈ reps n p, base n m p r = 5*m := by
  simp only [base,← mul_sum,all_rows c l]

theorem remove_small :
    ∑ i ∈ kids n p u r, score n m p i = ∑ i ∈ broad n p u r, score n m p i := by
  unfold broad
  rw [sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases e : Large n p i <;> simp [score,e]

theorem children_bound (a : Crossing n m p u) :
    (∑ i ∈ broad n p u r, score n m p i) + 3*(broad n p u r).card ≤ base n m u r := by
  have v : ∑ i ∈ broad n p u r, base n m p i ≤ base n m u r := by
    rw [← joined_rows a.refines a.fine]
    exact sum_le_sum_of_subset (filter_subset _ _)
  refine le_trans ?_ v
  rw [mul_comm 3,← Nat.nsmul_eq_mul,← sum_const,← sum_add_distrib]
  apply sum_le_sum
  intro i l
  obtain ⟨h,c,_,b⟩ := broad_iff.mp l
  exact (Nat.add_le_add le_rfl (reserve_bounds ..).1).trans_eq
    (exact_score a.size a.marked (rep_iff.mpr ⟨h,c⟩) b)

end

/-! When there is only one large child, either a row is added or the pivot moves from a row to a column. The latter change increases the score by exactly one even on a long chain. -/
section
variable {F X : Type} [Field F] [DecidableEq F]
  {n m k i j h r s t w l : ℕ} {B A : Grid F}
  {b o : Bool} {z y : Frame F} {d e : Offset F} {v : F} {q : Command F}
  {p u : Mem ℕ} {g : Mem Bool}
open Classical
variable {o₁ o₂ : Mem Bool} {S T : Finset ℕ}
variable (a : Nested n m p u)
namespace Nested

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

theorem one_gain (l : i ∈ broad n p u r) (g : ¬ Retains n m p u r) :
    score n m p i + 1 ≤ score n m u r := by
  obtain ⟨k,h,t,y⟩ := broad_iff.mp l
  have e := show Large n u r by rw [← t];exact (large_congr (a.coarse.fixed i k)).mpr (a.refines.large k y)
  rw [score,ite_eq_left y,score,ite_eq_left e]
  have c := a.contained (mem_filter.mp l).1
  have d := positive a.size a.marked (rep_iff.mpr ⟨k,h⟩) y
  by_cases v : rows n m p i = rows n m u r
  · have z := a.same_rows (mem_filter.mp l).1 v
    have w := a.pivot i (rep_iff.mpr ⟨k,h⟩) y (by rwa [t])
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

end Nested
end

/-! A single per-parent inequality pays both the opening and the merge case. At a node with several large children each child can be charged once. -/
section
variable {F X : Type} [Field F] [DecidableEq F]
  {n m k i j h r s t w l : ℕ} {B A : Grid F}
  {b o : Bool} {z y : Frame F} {v : F} {q : Command F}
  {p u : Mem ℕ} {g : Mem Bool}
open Classical
variable {o₁ o₂ : Mem Bool} {S T : Finset ℕ}
namespace Nested
variable (a : Nested n m p u)

include a

theorem retained_score (r₀ : r ∈ reps n u) (l : Retains n m p u r) :
    score n m p r = score n m u r := by
  have d := (a.refines.row_eq a.size (rep_iff.mp r₀).2).mpr l.2.2
  have b := a.refines.large (rep_iff.mp r₀).1 l.2.1
  rw [score,ite_eq_left l.2.1,score,ite_eq_left b,base,base,d]

theorem many_gain (h : 2 ≤ (broad n p u r).card) (v : Large n u r) :
    (∑ i ∈ broad n p u r, score n m p i) + (broad n p u r).card ≤ score n m u r := by
  have q := children_bound (r:=r) a.toCrossing
  have l := reserve_bounds m r
  rw [score,ite_eq_left v]
  omega

theorem gain (w : Wooded n m u) (r₀ : r ∈ reps n u) :
    (∑ i ∈ kids n p u r, score n m p i) + levy n m p u r ≤ score n m u r := by
  rw [remove_small,levy]
  by_cases h : Large n u r
  · by_cases v : Retains n m p u r
    · rw [ite_eq_right (fun d => d.2 v),a.kept r₀ v,sum_singleton,a.retained_score r₀ v]
      exact le_rfl
    rw [ite_eq_left ⟨h,v⟩]
    by_cases j : 2 ≤ (broad n p u r).card
    · rw [max_eq_right (by omega)]
      exact a.many_gain j h
    by_cases y : (broad n p u r).card = 0
    · have s := positive a.size w r₀ h
      have t := reserve_bounds m r
      rw [card_eq_zero.mp y,card_empty,sum_empty,score,ite_eq_left h]
      omega
    obtain ⟨k,l⟩ := card_eq_one.mp (by omega : (broad n p u r).card = 1)
    have d : k ∈ broad n p u r := by rw [l];exact mem_singleton_self _
    rw [l,sum_singleton,card_singleton,max_self]
    exact a.one_gain d v
  rw [ite_eq_right (fun d => h d.1),a.no_large h,sum_empty]
  exact Nat.zero_le _

end Nested
end

end NR53.Held.Online.Flex.Mass
