import NR15.Root.Job
import NR15.Root.Seed
import NR53.Skew

set_option autoImplicit false
noncomputable section
namespace NR15.Last
open NR53 NR53.Skew NR15.Root.Index NR15.Root.DNS Finset
variable {F : Type} [Field F] [DecidableEq F]

abbrev Request (F : Type) := (Grid F × Stack × Stack) × ℕ
abbrev Answer := Stack × Mem ℕ

def pivot (A : Grid F) (k : ℕ) (u v : Mem ℕ) : Matrix (Fin k) (Fin k) F :=
  Matrix.of fun i j => A (u i.val) (v j.val)

structure Correct (A : Grid F) (P Q : Finset ℕ) (u : ℕ) (y : Answer) : Prop where
  count : y.1.1 ≤ u
  sets : ∃ S T, S ⊆ P ∧ T ⊆ Q ∧ Stack.Lists y.1 S ∧ Stack.Lists (y.1.1,y.2) T
  good : ∀ k ≤ y.1.1, Regular (pivot A k y.1.2 y.2)
  full : y.1.1 < u → ∀ k > y.1.1, ∀ (i j : Fin k → ℕ),
    (∀ p, i p ∈ P) → (∀ p, j p ∈ Q) →
    ¬Regular (Matrix.of (fun p q => A (i p) (j q)))

def Sound (J : Job F (Request F) Answer) (δ C : ℝ) :=
  ∀ (A : Grid F) {l t : Stack} {P Q : Finset ℕ} {u G R : ℕ}, Stack.Lists l P →
    Stack.Lists t Q → Disjoint P Q → u ≤ G → G ≤ R → P.card + Q.card ≤ R → 1 ≤ R →
    ∃ y n, J.Runs ((A,l,t),u) y n ∧ Correct A P Q u y ∧
      (n:ℝ) ≤ C * (R:ℝ)^(2+δ) * Real.sqrt (G+1)

def Service (F : Type) [Field F] [DecidableEq F] :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∃ J : Job F (Request F) Answer, Sound J δ C
end NR15.Last
