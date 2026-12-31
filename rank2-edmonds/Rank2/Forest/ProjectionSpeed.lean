import Rank2.Forest.Station

/-! Explicit dense evaluation of the final test matrix from the
combinatorial state, center tables and one probe. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Station
open Internal Polynomial

abbrev Project (m p : ℕ) := Code (Chart m p) (Mat (Line m) (Line m))

def Projects {m p : ℕ} (Y : Memory m p) (q : Project m p) (w : ℕ) (P : ℕ[X]) :=
  ∀ (K : Type) [Field K] [DecidableEq K] (g : Gauge K) (h : ℕ)
    (C : Mid m K) (R : EntryTable m p K) (x : Fin m → K) (v : Probe p K),
    Small g h C → Small g h R → Small g h v → Fixed Y C R v →
    Reads g q (C,R,x,v) (Y.forest.Q C (R*v)) w (P.eval (h+m+p)) ∧
      Small g (P.eval (h+m+p)) (Y.forest.Q C (R*v))

def ProjectionSpeed :=
  ∃ (c : ℕ) (P : ℕ[X]), ∀ m p : ℕ, p ≤ 4*width m → ∀ Y : Memory m p,
    ∃ q : Project m p, Projects Y q (c*width m^2) P

end Rank2.Forest.Station
