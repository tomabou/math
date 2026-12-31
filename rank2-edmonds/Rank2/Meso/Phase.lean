import Rank2.Forest.State
import Rank2.Forest.Bands
import Rank2.Stage

/-! Interface at one fixed numerical rank. A phase either increases
the numerical rank or attains the prescribed gap. The next call may
reevaluate the pivot in either case, with no rank-gap oracle. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Meso
open Forest Pencil Internal Run Polynomial

variable {d n p m : ℕ}

abbrev Tables (n p m : ℕ) : Wire :=
  Both (Mat (Fin n) (Line m)) (Both (Mat (Line m) (Line m)) (Mat (Line m) (Fin p)))
abbrev Phase (d n p m : ℕ) := Code (Both (Point d) (Both (Point m) (Tables n p m))) (Point m)

def PhaseOK (q : Phase d n p m) (k w : ℕ) (H : ℕ[X]) :=
  ∀ (K : Type) [Field K] [DecidableEq K] (g : Gauge K)
    (b h : ℕ) (z : Fin d → K) (a : Data n p m K) (s : Support m) (x : Fin m → K)
    (r : ℕ) (L : Matrix (Fin n) (Line m) K) (C : Mid m K) (R : Matrix (Line m) (Fin p) K),
    Stage.Alphabet g b z → InputBound g b a → Stage.Bounded g h x →
    Forest.State a s x r L C R →
    ∃ y : Fin m → K, Meets (q.run (height g) (z,x,L,C,R)) y w (H.eval (b+d+m+h)) ∧
      Stage.Bounded g (h+2*b+3) y ∧
      (r < numeric a s y ∨ Stage.Close a s y k)

def SmallPhase (ε : ℝ) :=
  ∃ c : ℕ, ∃ D : ℝ, ∃ H : ℕ[X], 0 < D ∧ ∀ d n p m, Stage.Size d n p m c →
    ∃ q : Phase d n p m, ∃ w : ℕ, PhaseOK q 0 w H ∧
      (w : ℝ) ≤ D*(width m : ℝ)^(5/2+ε)

def MidPhase (ε : ℝ) :=
  ∀ (α β x : ℝ), Stripe.MiddleBand α β x →
    ∃ c : ℕ, ∃ D : ℝ, ∃ H : ℕ[X], 0 < D ∧ ∀ d n p m k,
    Stage.Size d n p m c → ⌈(width m:ℝ)^α⌉₊ ≤ k → k ≤ ⌈(width m:ℝ)^x⌉₊ →
    ∃ q : Phase d n p m, ∃ w : ℕ, PhaseOK q k w H ∧
      (w : ℝ)*k ≤ D*(width m : ℝ)^(599/200+ε)

end Rank2.Meso
