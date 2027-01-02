import NR53.SlotBlockIndex

/-! Bridge from the maintained tournament table to counts of occupied slots in every dyadic block. -/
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

def Counts (H : ℕ) (S : Finset ℕ) (B : Board) :=
  ∀ h ≤ H, ∀ i, size (B h i) = #(block S h i)

theorem height_le (H : ℕ) : H ≤ Bisect.depth (2^H) := by
  unfold Bisect.depth logFactor
  exact Nat.le.step (Nat.le_log_of_pow_le (by decide) (Nat.le_add_right _ _))

def signs (S : Finset ℕ) := fun j => if j ∈ S then 1 else 0

def Registers (H : ℕ) (S : Finset ℕ) (B : Board) :=
  Valid (2^H) (signs S) B

theorem Registers.counts (d : Registers H S B) : Counts H S B := by
  intro h l i
  rw [d.exact_at h (l.trans (height_le H)),(levels _ _ _).count]
  congr 1
  ext j
  simp [signs,zone_iff,and_comm]

theorem Registers.width (d : Registers H S B) (e : a ∈ S) : a < 2^H := by
  by_contra! l
  have u := d.small a l
  simp [signs,e] at u

theorem Registers.enable (d : Registers H S B) (e : a < 2^H) :
    Registers H (insert a S) (update (2^H) B a 1) := by
  have u : signs (insert a S) = store (signs S) a 1 := by
    funext i
    by_cases r : i = a
    · simp [r,signs]
    simp [signs,store,r]
  unfold Registers
  rw [u]
  exact d.set e 1

theorem Registers.disable (d : Registers H S B) (e : a < 2^H) :
    Registers H (S.erase a) (update (2^H) B a 0) := by
  have u : signs (S.erase a) = store (signs S) a 0 := by
    funext i
    by_cases r : i = a
    · simp [r,signs]
    simp [signs,store,r]
  unfold Registers
  rw [u]
  exact d.set e 0

end NR53.OrderTree
