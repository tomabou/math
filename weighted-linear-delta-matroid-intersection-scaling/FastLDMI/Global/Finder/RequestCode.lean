import FastLDMI.Global.Finder.RequestFamily

/-! # Weighted small-star algorithms with an explicit recursive call argument -/

open Matrix Finset LDMI Sum
namespace FastLDMI.Global.Finder.Tied
open Numeric.Dispatch TS2.Recursive Scaling
noncomputable section


/-- A source is code. Its time and value laws need only hold for the
lengths requested by the small-star expansion. -/
structure Source (K : Type) where
  solver : ∀ i, Logger i K
  det : ∀ i, Task.Deterministic (solver i)

variable {K : Type} [Field K] {N hstar h c : ℕ}

def Source.Legal (s : Source K) (N hstar h c : ℕ) :=
  ∀ i, i ≤ 12*hstar → Logging (s.solver i) N h (c*(i+1)^2*root (i+1))

/-- The compiler receives the numerical dimension and the procedure to
invoke on smaller problems. The map ι supplies the order of physical
addresses on the ambient index type. It does not have access to the prices. -/
structure Compiler where
  task : ∀ (V K : Type) [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
    (ι : V ≃ Fin (Fintype.card V)) (N : ℕ) (s : Source K) (a : ℕ), Process V K a
  det : ∀ (V K : Type) [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
    (ι : V ≃ Fin (Fintype.card V)) (N : ℕ) (s : Source K) (a : ℕ), Task.Deterministic (task V K ι N s a)

def Compiler.Valid (p : Compiler) (ε : ℝ) (h : ℕ → ℕ) : Prop :=
  ∃ f, Series f ε ∧
    ∀ (V K : Type) [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
      (ι : V ≃ Fin (Fintype.card V)) (N hstar c : ℕ), 0 < N → Fintype.card V ≤ N →
      ∀ s : Source K, s.Legal N hstar (h N) c →
      ∀ a, a ≤ hstar → a ≤ Fintype.card V → Verified (p.task V K ι N s a) N (f N) c

def Compiled : Prop :=
  ∀ (ε : ℝ), 0 < ε → ∀ h : ℕ → ℕ, Series h 0 → (∀ n, 0 < n → 0 < h n) →
    ∃ p : Compiler, p.Valid ε h

end
end FastLDMI.Global.Finder.Tied
