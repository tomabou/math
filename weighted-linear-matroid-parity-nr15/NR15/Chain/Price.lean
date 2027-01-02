import NR15.Chain.Carry

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Chain

open NR53 Front Wedge Phys Repair NR15.Bank NR15.Ridge NR15.Handoff
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n b H N h J i k l m o t d R Q : ℕ}
 {a a₀ a₁ a₂ : Old F n} {b₀ b₁ b₂ : New F n} {z z' : Cabinet F}
 {p : Mouth.Scale} {S E U : Set (Fin n)} {χ : Fin n → Bool}
 {f : Mem Bool} {v w A V : Grid F} {m₀ m₁ m₂ : Mem ℕ}
 {G G₁ G₂ : Matrix (Fin n) (Fin n) F}
 {X : Type} {goal : Actual.Middle.Target F X n} {r : Actual.Middle.Layer F n}
 {ι : Type*} {T : ι → ℝ} {δ c₀ c₁ c₂ : ℝ} {book : Mem Page}
 {L L₁ L₂ L₃ : List (Stroke F n)}
 {κ : Spin.Archive F (Fin n)} {X₀ : List (Fin n)} {c : Deck F n} {σ : Fin n → ℤ}
variable {x : Task F} {y y₁ y₂ : Answer F} {s : Call F} {W : ℕ → Fin n → F}

variable {j u d₁ d₂ t₁ t₂ k₁ k₂ : ℕ} {E₁ E₂ S₁ S₂ : Set (Fin n)}

variable {Z : Grid F × Grid F}

def amount (δ : ℝ) (N H : ℕ) (j r : ℕ) :=
  (j:ℝ) + ((logFactor N:ℝ)+1)*bid δ N H r

theorem estimate (d₀ : 0 ≤ δ) (h₀ : 0 < H) (j : ℕ) (q : Q ≤ u) :
    bid δ N H Q ≤ amount δ N H j u := by
  apply (bid_mono d₀ h₀ q).trans
  refine le_add_of_nonneg_of_le (Nat.cast_nonneg _) (le_mul_of_one_le_left ?_ ?_)
  · exact mul_nonneg (zero_le_one.trans (Volume.rate_pos d₀ h₀ _)) (Nat.cast_nonneg _)
  exact le_add_of_nonneg_left (Nat.cast_nonneg _)

def sum (N t : ℕ) (p : Mouth.Scale) (S : Set (Fin n)) (v : ℕ) :=
  2*(N*(t+1))+v+Mouth.mass p S

theorem sum_le (e : d ≤ N) (v : ℕ) : N*(t+1)+v+(d+Mouth.mass p S) ≤ sum N t p S v := by
  unfold sum
  have : N ≤ N*(t+1) := Nat.le_mul_of_pos_right N (Nat.succ_pos t)
  omega

theorem budget (d₀ : 0 ≤ δ) (h₀ : 0 < H) :
    Budget δ p H N h J κ X₀ b₀ b₁ c σ L L₃ S E t j (logFactor N+1) ≤
      amount δ N H j (sum N t p S
        (Volume.cost p h κ X₀ (deck n b₀.state) (deck n b₁.state) c σ L L₃ J)) := by
  unfold Budget amount
  rw [Nat.cast_add,Nat.cast_one]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply bid_mono d₀ h₀
  unfold count sum
  rw [Nat.mul_add]
  omega

end NR15.Chain
