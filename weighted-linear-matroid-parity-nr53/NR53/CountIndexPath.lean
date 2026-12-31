import NR53.CountIndexTable
import NR53.SlotBlockCharge

/-! A single upward scan inspects counts, tracking the power of two and capacity instead of having a primitive exponentiation instruction. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.OrderTree
open Finset
variable {S T U V : Finset ℕ} {a b c d e f g h i j k l m n p q r s t u v w x y z H : ℕ}
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X : Type}
open PriorityTree
variable {B : Board} {A : Mem ℕ} {T₀ : I → ℝ}
  {e₀ : I → X} {h₀ i₀ a₀ j₀ r₀ : X → ℕ} {B₀ : X → Board}

abbrev Lane := (ℕ × ℕ) × ℕ × ℕ
def ascend (B : Board) (a h : ℕ) (y : Lane) : Lane :=
  let i := a/y.2.2
  let v := 2*y.2.2
  (if size (B h i) < y.2.1 then y.1 else (h+1,v),(3*y.2.1+1)/2,v)
def ladder (B : Board) (a : ℕ) := scan ((0,1),1,1) (ascend B a)

theorem Counts.path (c : Counts H S B) (a : ℕ) (e : k ≤ H) :
    let x := ladder B a k
    x.2 = (limit k,2^k) ∧ x.1.2 = 2^x.1.1 ∧ x.1.1 ≤ k ∧
    (∀ r, x.1.1 ≤ r → r < k → #(strip S a r) < limit r) ∧
    (x.1.1 = 0 ∨ ∃ j, x.1.1 = j+1 ∧ limit j ≤ #(strip S a j)) := by
  induction k with
  | zero => exact ⟨rfl,rfl,le_rfl,fun _ _ l => (Nat.not_lt_zero _ l).elim,.inl rfl⟩
  | succ k ih =>
    obtain ⟨p,u,t,v,y⟩ := ih (by omega)
    rw [show ladder B a (k+1) = ascend B a k (ladder B a k) from rfl]
    have z : size (B k (a / 2^k)) = #(strip S a k) := c k (by omega) _
    simp only [ascend,p,pow_succ' 2 k,show limit (k+1) = (3*limit k+1)/2 from rfl,z]
    by_cases b : #(strip S a k) < limit k
    · rw [ite_eq_left b]
      refine ⟨trivial,u,by omega,fun r l m => ?_,y⟩
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ m) with rfl|r₀
      · exact b
      exact v r l r₀
    rw [ite_eq_right b]
    exact ⟨trivial,(pow_succ' ..).symm,le_rfl,fun _ r l => (l.not_ge r).elim,
      .inr ⟨k,rfl,le_of_not_gt b⟩⟩

theorem Counts.pick (c : Counts H S B) (a : ℕ) (e : #S < limit H) :
    Choice S a H (ladder B a H).1.1 := by
  obtain ⟨_,_,l,u,m⟩ := c.path a le_rfl
  refine ⟨l,fun r t q => ?_,m⟩
  rcases q.eq_or_lt with rfl|z
  · exact lt_of_le_of_lt (card_le_card (block_sub ..)) e
  exact u _ t z

end NR53.OrderTree
