import FastLDMI.Global.Finder.RequestRoot

/-! # Uniform families used in the compressed root calculation -/

open Matrix Finset LDMI Sum
namespace FastLDMI.Global.Finder
open Polar Arbor Scaling
noncomputable section

def Compressed.Available : Prop :=
  ∀ (ε : ℝ), 0 < ε → ∃ p c, Compressed.Uniform p c ε

def Tied.Available : Prop :=
  ∀ (ε : ℝ), 0 < ε → ∀ h : ℕ → ℕ, Series h 0 → (∀ n, 0 < n → 0 < h n) →
    ∃ f, Series f ε ∧
      ∀ (V K : Type) [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
        (N hstar c : ℕ), 0 < N → Fintype.card V ≤ N →
        Tied.history K N hstar (h N) c →
        ∀ a, a ≤ hstar → a ≤ Fintype.card V →
          ∃ p : Tied.Process V K a, Tied.Verified p N (f N) c

end
end FastLDMI.Global.Finder
