import NR53.MassFull
import NR53.MassPairs

/-! When a small class changes its representative, at most two addresses are affected per coarse root. This counts the unobserved root swaps as well. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Held.Online.Flex.Mass
open Finset NR53.Held.Online.Sweep
open Windows.Pending (span)
variable {F X : Type} [Field F] [DecidableEq F]
  {n m k i j h r s t w l : ℕ} {B A : Grid F}
  {b o : Bool} {z y : Frame F} {v : F} {q : Command F}
  {p u : Mem ℕ} {g : Mem Bool}
open Classical
variable {o₁ o₂ : Mem Bool} {S T : Finset ℕ}
variable {p' : Mem ℕ}

def alteredAt (n : ℕ) (p u : Mem ℕ) :=
  (range n).filter fun i => p i ≠ u i

def subtle (n : ℕ) (p u : Mem ℕ) :=
  (alteredAt n p u).filter fun i => ¬ Large n u i

def switches (n : ℕ) (p u : Mem ℕ) :=
  (subtle n p u).image u

theorem mem_altered : i ∈ alteredAt n p u ↔ i < n ∧ p i ≠ u i := by
  simp [alteredAt]

theorem altered_le : (alteredAt n p u).card ≤ n :=
  (card_filter_le ..).trans (card_range _).le

theorem switch_at (v : i ∈ switches n p u) :
    ∃ j < n, p j ≠ u j ∧ ¬Large n u j ∧ u j = i := by
  obtain ⟨j,y,rfl⟩ := mem_image.mp v
  obtain ⟨d,z⟩ := mem_filter.mp y
  exact ⟨j,(mem_altered.mp d).1,(mem_altered.mp d).2,z,rfl⟩

theorem subtle_le (c : Classes n u) :
    (subtle n p u).card ≤ 2 * (switches n p u).card := by
  have l : subtle n p u ⊆ (switches n p u).biUnion (group n u) := by
    intro i h
    have z := (mem_altered.mp (mem_filter.mp h).1).1
    exact mem_biUnion.mpr ⟨u i,mem_image_of_mem u h,member.mpr ⟨z,(c.fixed _ z).symm⟩⟩
  refine (card_le_card l).trans (card_biUnion_le.trans ?_)
  have h (j) (e : j ∈ switches n p u) : (group n u j).card ≤ 2 := by
    obtain ⟨i,q,_,g,rfl⟩ := switch_at e
    exact le_of_not_gt (mt (large_congr (c.fixed i q)).mp g)
  simpa only [sum_const,smul_eq_mul,mul_comm] using sum_le_sum h

/-! Count all label writes in a refinement, including those that are invisible in the command counts. Large changed children force a transfer charge. -/
def amount (n m : ℕ) (p : Mem ℕ) (g : Mem Bool) :=
  n*account n m p g + coins n n p g

theorem amount_le (c : Classes n p) (h : m ≤ n) :
    amount n m p g ≤ n*(10*m)+2*n :=
  Nat.add_le_add (Nat.mul_le_mul_left _ (account_bound c h)) coins_le

theorem Later.amount_le (h : Later n o₁ o₂) :
    amount n m p o₂ ≤ amount n m p o₁ :=
  Nat.add_le_add (Nat.mul_le_mul_left _ h.account_le) (h.coins_le le_rfl)

theorem shifted_eq (c : Crossing n m p u) (s : Side n p u g o) :
    coins n n (landing p u o) g + (shifted n n p u).card =
      coins n n (basisOf p u o) g := by
  rw [coins,shifted,card_filter,← sum_add_distrib]
  exact sum_congr rfl fun _ h => s.debit c (mem_range.mp h)

theorem Nested.label_writes (c : Nested n m p u) :
    (alteredAt n p u).card ≤
      n*traffic n m p u + (shifted n n p u).card + 2*(switches n p u).card := by
  by_cases h : 0 < traffic n m p u
  · have r : n ≤ n*traffic n m p u := le_mul_of_one_le_right (Nat.zero_le n) h
    exact altered_le.trans (by omega)
  have s : alteredAt n p u ⊆ shifted n n p u ∪ subtle n p u := by
    intro i x
    obtain ⟨q,d⟩ := mem_altered.mp x
    by_cases z : Large n u i
    · apply mem_union_left
      refine mem_filter.mpr ⟨mem_range.mpr q,?_,z⟩
      intro v
      have a : p i ∈ sends n m p u true := by
        have w := c.fine.fixed i q
        exact send_iff.mpr ⟨c.fine.bound i q,w,(large_congr w).mpr v,
          fun e => d (e.symm.trans (c.refines i q))⟩
      exact h ((card_pos.mpr ⟨_,a⟩).trans_le (send_count c))
    exact mem_union_right _ (mem_filter.mpr ⟨x,z⟩)
  exact (card_le_card s).trans ((card_union_le ..).trans
    (Nat.add_le_add (Nat.le_add_left ..) (subtle_le c.coarse)))

/-! The account for reversing a split telescopes across changes of active status. Only the small-class switches remain to be billed separately. -/
theorem Nested.amount_up (c : Nested n m p u) (h : Wooded n m u) (a : Side n p u g true) :
    amount n m u g ≤ amount n m p g := by
  have d : account n m u g ≤ account n m p g :=
    (Nat.le_add_right ..).trans (c.merging h a)
  have q := shifted_eq c.toCrossing a
  rw [landing,basisOf,ite_eq_left rfl,ite_eq_left rfl] at q
  have t : coins n n u g ≤ coins n n p g := (Nat.le_add_right ..).trans_eq q
  exact Nat.add_le_add (Nat.mul_le_mul_left _ d) t

theorem Nested.amount_down (c : Nested n m p u) (h : Wooded n m u) (a : Side n p u g false) :
    amount n m p g + (alteredAt n p u).card ≤
      amount n m u g + 2*(switches n p u).card := by
  have d := Nat.mul_le_mul_left n (c.opening h a)
  rw [Nat.mul_add] at d
  have t := shifted_eq c.toCrossing a
  rw [landing,basisOf,ite_eq_right Bool.false_ne_true,ite_eq_right Bool.false_ne_true] at t
  have b := c.label_writes
  unfold amount
  omega

theorem amount_step (x : Nested n m p u) (y : Nested n m p' u) (z : Wooded n m u)
    (d : Side n p u g true) (e : Side n p' u g false) (w : Later n g o₁) :
    amount n m p' o₁ + (alteredAt n p' u).card ≤
      amount n m p g + 2*(switches n p' u).card :=
  (Nat.add_le_add w.amount_le le_rfl).trans ((y.amount_down z e).trans
    (Nat.add_le_add (x.amount_up z d) le_rfl))

end NR53.Held.Online.Flex.Mass
