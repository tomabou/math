import NR53.SweepBoth

/-! The rectangular table has a distinguished source at index zero. Each other class has a representative and at least one further axis. Branching is detected by counting axes in the class. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Held.Online.Flex
open Finset Sweep
open Windows.Pending (span)
variable {F X : Type} [Field F] [DecidableEq F]
  {n m k i j h r s t w l : ℕ} {B A : Grid F}
  {b o : Bool} {z y : Frame F} {d e : Offset F} {v : F} {q : Command F}
  {p u : Mem ℕ} {g : Mem Bool} {a : Ray F}

structure Classes (n : ℕ) (p : Mem ℕ) : Prop where
  origin : p 0 = 0
  bound : ∀ i < n, p i < n
  fixed : ∀ i < n, p (p i) = p i
  real : ∀ i < n, i ≠ 0 → p i ≠ 0
  mate : ∀ i < n, i ≠ 0 → ∃ j < n, p j = p i ∧ j ≠ p i

def group (n : ℕ) (p : Mem ℕ) (i : ℕ) := (range n).filter (fun j => p j = p i)
def Large (n : ℕ) (p : Mem ℕ) (i : ℕ) := 2 < (group n p i).card
def Flags (n : ℕ) (p : Mem ℕ) (g : Mem Bool) := ∀ i < n, g i = true ↔ Large n p i
def Using (n : ℕ) (p : Mem ℕ) (d : Offset F) := ∀ i < n, (d i).2 ≠ 0 → (d i).1 = p i
def Refines (n : ℕ) (p u : Mem ℕ) := ∀ i < n, u (p i) = u i

theorem member : j ∈ group n p i ↔ j < n ∧ p j = p i := by simp [group]

theorem same (e : p i = p j) : group n p i = group n p j := by simp [group,e]

theorem large_congr (e : p i = p j) : Large n p i ↔ Large n p j := by rw [Large,Large,same e]

theorem at_most_two (a : ¬ Large n p i) (l : i < n) (v : j < n) (b : p j = p i)
    (x : j ≠ i) (r : k < n) (s : p k = p i) : k = i ∨ k = j := by
  have e : ({i,j} : Finset ℕ) = group n p i := by
    refine eq_of_subset_of_card_le ?_ ?_
    · simp only [insert_subset_iff,singleton_subset_iff,member]
      exact ⟨⟨l,trivial⟩,v,b⟩
    · rw [card_pair x.symm];exact le_of_not_gt a
  have u : k ∈ group n p i := member.mpr ⟨r,s⟩
  rw [← e,mem_insert,mem_singleton] at u
  exact u

theorem small_iff (x : i < n) (y : j < n) (a : p j = p i) (e : i ≠ j) :
    ¬ Large n p i ↔ ∀ k < n, p k = p i → k = i ∨ k = j := by
  refine ⟨fun d _ h u => at_most_two d x y a e.symm h u,fun d => ?_⟩
  have l : group n p i ⊆ {i,j} := by
    intro k h
    simpa only [mem_insert,mem_singleton] using d _ (member.mp h).1 (member.mp h).2
  exact not_lt.mpr ((card_le_card l).trans_eq (card_pair e))

theorem Refines.group_sub (h : Refines n p u) (l : i < n) : group n p i ⊆ group n u i := by
  intro k m
  obtain ⟨r,a⟩ := member.mp m
  exact member.mpr ⟨r,by rw [← h k r,a,h i l]⟩

theorem Refines.large (h : Refines n p u) (l : i < n) (a : Large n p i) :
    Large n u i := a.trans_le (card_le_card (h.group_sub l))

theorem Classes.origin_small (h : Classes n p) : ¬ Large n p 0 := by
  have a : group n p 0 ⊆ {0} := by
    intro i e
    obtain ⟨v,y⟩ := member.mp e
    exact mem_singleton.mpr (by_contra fun b => h.real i v b (y.trans h.origin))
  have b := card_le_card a
  rw [card_singleton] at b
  exact not_lt.mpr (b.trans (by decide))

/-! One scalar pass counts each class and its row axes, and records a noncentral member, when present. Counts are kept separately even for classes with the same number of axes. -/
abbrev Summary := Mem (ℕ × ℕ × ℕ)

def record (m : ℕ) (p : Mem ℕ) (i : ℕ) (s : Summary) : Summary :=
  let r := p i
  let q := s r
  store s r (q.1+1,q.2.1 + (if i < m then 1 else 0),if i = r then q.2.2 else i)

def tally (m : ℕ) (p : Mem ℕ) := scan (fun _ => (0,0,0)) (record m p)
def region (p : Mem ℕ) (j k : ℕ) := (range k).filter (fun i => p i = j)
def flags (n : ℕ) (p : Mem ℕ) (s : Summary) :=
  tab false n (fun i => decide (2 < (s (p i)).1))

theorem cardinalities :
    (tally m p k j).1 = (region p j k).card ∧
    (tally m p k j).2.1 = ((region p j k).filter (fun i => i < m)).card := by
  induction k with
  | zero => simp [tally,scan,region]
  | succ k ih =>
    change (record m p k (tally m p k) j).1 = _ ∧ (record m p k (tally m p k) j).2.1 = _
    have l : k ∉ region p j k := by simp [region]
    have h : k ∉ (region p j k).filter (fun i => i < m) := fun a => l (mem_filter.mp a).1
    have w : region p j (k+1) =
        if p k = j then insert k (region p j k) else region p j k := by
      simp [region,range_add_one,filter_insert]
    by_cases a : p k = j
    · rw [w,ite_eq_left a,filter_insert,card_insert_of_notMem l]
      simp only [record,a,store_same,ih.1,ih.2]
      split <;> simp [card_insert_of_notMem h]
    · simp only [w,ite_eq_right a,record,store_other _ _ (Ne.symm a),ih.1,ih.2,and_self]

theorem witness (e : i < k) (a : p i = j) (d : i ≠ j) :
    let r := (tally m p k j).2.2
    r < k ∧ p r = j ∧ r ≠ j := by
  induction k with
  | zero => omega
  | succ k ih =>
    change let r := (record m p k (tally m p k) j).2.2
           r < k+1 ∧ p r = j ∧ r ≠ j
    by_cases u : p k = j ∧ k ≠ j
    · simp only [record,u.1,store_same,ite_eq_right u.2]
      exact ⟨Nat.lt_succ_self k,trivial,u.2⟩
    have l : i < k := by
      exact lt_of_le_of_ne (Nat.le_of_lt_succ e) (fun h => u (h ▸ (show p i = j ∧ i ≠ j from ⟨a,d⟩)))
    have y := ih l
    have v : (record m p k (tally m p k) j).2.2 = (tally m p k j).2.2 := by
      by_cases x : p k = j
      · have t : k = j := by_contra fun b => u ⟨x,b⟩
        simp only [record,x,store_same,ite_eq_left t]
      simp only [record,store_other _ _ (Ne.symm x)]
    simp only [v]
    exact ⟨y.1.trans (Nat.lt_succ_self _),y.2⟩

theorem flags_correct : Flags n p (flags n p (tally m p n)) := by
  intro i a
  simp only [flags,tab_in _ _ a,decide_eq_true_eq,cardinalities.1,region,Large,group]

end NR53.Held.Online.Flex
