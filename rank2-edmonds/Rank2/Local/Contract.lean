import Rank2.Stage
import Rank2.Large.Specialize

/-! One complete local improvement, with all sites available.
An inactive input variable may have its two middle coordinates
zeroed by the caller. No selected support is supplied as advice. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Local.Improve
open Matrix Run Transfer Pencil Polynomial

variable {d n p m k w : ℕ}

abbrev Data (d n p m : ℕ) :=
  Both (Point d) (Both (Mat (Fin n) (Line m))
    (Both (Mat (Line m) (Line m)) (Mat (Line m) (Fin p))))

abbrev Step (d n p m : ℕ) := Code (Data d n p m) (Both Flag (Point m))

def Wins (q : Step d n p m) (k w : ℕ) (H : ℕ[X]) :=
  ∀ (K : Type) [Field K] [DecidableEq K] (g : Gauge K) (h : ℕ) (z : Fin d → K)
    (A : Matrix (Fin n) (Line m) K) (B : Matrix (Line m) (Line m) K)
    (D : Matrix (Line m) (Fin p) K),
    2 ≤ h → Stage.Alphabet g h z → Small g h A → Small g h B → Small g h D →
    ∃ (f : Bool) (x : Fin m → K),
      Meets (q.run (height g) (z,A,B,D)) (f,x) w (H.eval (h+d+m+k)) ∧
      (∀ i, x i = 0 ∨ x i ∈ Set.range z) ∧
      (Finset.univ.filter (fun i => x i ≠ 0)).card ≤ 64*k^4 ∧
      (f = true → regular B (scales x) ∧ A*res B (scales x)*D ≠ 0) ∧
      (f = false → Large.response A B D Finset.univ * k^2 ≤ 100*m)

def Speed (ε : ℝ) :=
  ∀ E : ℕ, ∃ (c : ℕ) (D : ℝ) (H : ℕ[X]), 0 < D ∧
    ∀ d n p m k : ℕ, 0 < k → k^7 ≤ E*width m → Stage.Size d n p m c →
    ∃ (q : Step d n p m) (w : ℕ), Wins q k w H ∧
      (w:ℝ) ≤ D*(width m:ℝ)^ε*((width m:ℝ)^2+width m*(k:ℝ)^9)

end Rank2.Local.Improve
