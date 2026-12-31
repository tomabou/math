import Rank2.Prime.Weighted

/-! The prime-graph call at a universal vertex returns a support
of size at most four. This leaves room for one earlier displacement. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Cut
open Polynomial
open Rank2.Prime (Full clean)

abbrev CrownReply (m : ℕ) := Both Flag (Table (Fin 4) (AddrV m))
abbrev CrownSolver (d m : ℕ) := Code (DenseRaw d m) (CrownReply m)

variable {m d : ℕ} {K : Type} [Field K]

def CrownAnswer (a : Left m K) (C : Mid m K) (b : Right m K) (y : CrownReply m K) :=
  (y.1 = false ∧ Vanishes a C b (Support.all m) 0) ∨
  (y.1 = true ∧ ¬Vanishes a C b (included (Set.range y.2)) 0)

def CrownCorrect (q : CrownSolver d m) (w : ℕ) (P : ℕ[X]) :=
  ∀ (K : Type) [Field K] [DecidableEq K] (g : Gauge K) (h : ℕ)
    (z : Fin d → K) (a : Left m K) (C : Mid m K) (b : Right m K)
    (hi : Admissible g h z a C b), Naji.Prime (system hi.pairwise hi.active).edge →
    Full (clean (Rect.normal a C b)) → (∃ k, Whole (Rect.normal a C b) k) →
    Yields g q (normalized z a C b) (CrownAnswer a C b) w (P.eval (h+d+m))

def CrownSpeed (ε : ℝ) :=
  ∃ (c : ℕ) (D : ℝ) (P : ℕ[X]), 0 < D ∧
    ∀ d m : ℕ, 5 ≤ m → c*width m ^ 2 ≤ d →
      ∃ (q : CrownSolver d m) (w : ℕ),
        CrownCorrect q w P ∧ (w:ℝ) ≤ D*(width m:ℝ)^(9/4+ε)

end Rank2.Internal.Cut

