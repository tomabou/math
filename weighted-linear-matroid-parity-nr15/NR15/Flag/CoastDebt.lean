import NR15.Flag.DebtCharge
/-! Charge a suffix of slots without knowing its future cut.
The first slot and the first nonempty portion may both be
exceptions. A slot has either one or two numerical stages. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Debt
open NR53 Finset
open scoped Classical
variable {A B C i j k l m n o p r t u v : ℕ}
variable {X Y Z : Rule} {f g : ℕ → ℕ}

structure Slots (f : ℕ → ℕ) (n : ℕ) : Prop where
  start : f 0 = 0
  inc : ∀ i < n, f i < f (i+1)
  short : ∀ i < n, f (i+1) ≤ f i + 2

namespace Slots
variable (s : Slots f n)
include s
theorem mono (a : i ≤ j) (b : j ≤ n) : f i ≤ f j := by
  induction a with
  | refl => exact le_rfl
  | @step j _ ih => exact (ih (by omega)).trans (s.inc j b).le

theorem diff (a : i ≤ j) (b : j ≤ n) : f j - f i ≤ 2*(j-i) := by
  induction a with
  | refl => omega
  | @step j h ih =>
    have tr := ih (by omega)
    change f (j+1) - f i ≤ 2*(j+1-i)
    rw [Nat.add_comm j 1,Nat.add_sub_assoc h,Nat.left_distrib]
    refine Nat.sub_le_iff_le_add.mpr ?_
    have w := Nat.sub_le_iff_le_add.mp tr
    rw [Nat.add_comm 1 j]
    exact (s.short j b).trans (by omega)

theorem total : f n ≤ 2*n := by simpa [s.start] using s.diff (Nat.zero_le _) le_rfl

end Slots

structure PaidThrough (X : Rule) (A B n i : ℕ) (f g : ℕ → ℕ) : Prop where
  steps : Slots f n
  next : ∀ j, i ≤ j → j < n → 0 < g j →
    ∃ q, Good X (f (j+1)) (f n-f (j+1)) q ∧ use (f (j+1)) (f n-f (j+1)) q ≤ g (n-1)

namespace PaidThrough
variable (s : PaidThrough X A B n i f g) {D : ℕ}
include s

theorem prefix_cost (a : i ≤ j) (b : j ≤ n) :
    value X A B (f i) (f n-f i) ≤
      2*(j-i)*A + value X A B (f j) (f n-f j) := by
  have u := combine X A B (f i) (f j-f i) (f n-f j)
  have k := s.steps.mono a b
  have g := s.steps.mono b le_rfl
  rw [show f j-f i + (f n-f j) = f n-f i by omega,Nat.add_sub_of_le k] at u
  exact u.trans (Nat.add_le_add_right ((ceiling ..).trans
    (Nat.mul_le_mul_right _ (s.steps.diff a b))) _)

def gone (i n : ℕ) (g : ℕ → ℕ) := (Ico i n).filter (fun j => g j = 0)

theorem released (b : i ≤ n) :
    value X A B (f i) (f n-f i) ≤
      3*A+2*#(gone i n g)*A+B*g (n-1) := by
  by_cases h : ∃ j, i ≤ j ∧ j < n ∧ 0 < g j
  · let j := Nat.find h
    obtain ⟨l,r,e⟩ := Nat.find_spec h
    change i ≤ j at l
    change j < n at r
    have t : Ico i j ⊆ gone i n g := by
      intro k w
      obtain ⟨a,c⟩ := mem_Ico.mp w
      exact mem_filter.mpr ⟨mem_Ico.mpr ⟨a,c.trans r⟩,Nat.eq_zero_of_not_pos
        (fun v => Nat.find_min h c ⟨a,c.trans r,v⟩)⟩
    have y := card_le_card t
    rw [Nat.card_Ico] at y
    obtain ⟨q,u,v⟩ := s.next j l r e
    have a := s.prefix_cost (j:=j+1) (by omega) r
    have k : 2*(j+1-i)*A ≤ 2*#(gone i n g)*A+2*A := by
      rw [← Nat.add_mul]
      exact Nat.mul_le_mul_right _ (by omega)
    have m := (visit u A B).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ v) _)
    omega
  have t : Ico i n ⊆ gone i n g := fun k w =>
    mem_filter.mpr ⟨w,Nat.eq_zero_of_not_pos (fun t => h ⟨k,(mem_Ico.mp w).1,(mem_Ico.mp w).2,t⟩)⟩
  have y := card_le_card t
  rw [Nat.card_Ico] at y
  have w := s.prefix_cost b le_rfl
  rw [Nat.sub_self,empty] at w
  have z := Nat.mul_le_mul_right A (Nat.mul_le_mul_left 2 y)
  omega

end PaidThrough
end NR15.Flag.Debt

