import Rank2.Internal.Contract

/-! Decision-only contract for a compressed connected scalar block.
The input and the polarity of the flag coincide with the witness
version. An unsuccessful decision needs no new displacement. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Decision
open Run Pencil Transfer Polynomial
open Forest (Tree)
open Bridge

abbrev Solver (d m : ℕ) := Code (Input d m) Flag

def Correct {d m : ℕ} (q : Solver d m) (w : ℕ) (P : ℕ[X]) : Prop :=
  ∀ (K : Type) [Field K] [DecidableEq K] (g : Gauge K) (c h : ℕ)
    (z : Fin d → K) (T : Tree (Support.all m))
    (a : Left m K) (B : Mid m K) (b : Right m K),
    Stage.Alphabet g c z → Small g h a → Small g h B → Small g h b →
    a = T.predicted B b → Safe T B b →
    ∃ f, Meets (q.run (height g) (z,T.parent,a,B,b)) f w (P.eval (c+h+d+m)) ∧
      (f = false ↔ Vanishes (T.predicted B b) B b (Support.all m) 0)

def Speed (ε : ℝ) : Prop :=
  ∃ (c : ℕ) (D : ℝ) (P : ℕ[X]), 0 < D ∧
    ∀ d m : ℕ, c * width m ^ 2 ≤ d → ∃ (q : Solver d m) (w : ℕ),
      Correct q w P ∧ (w:ℝ) ≤ D*(width m:ℝ)^(9/4+ε)

end Rank2.Internal.Decision

