import Rank2.Internal.PrimeContract

/-! From a nonzero defect to a universal vertex, an exposed prime bag,
or a witness. The output at the exposed bag records only its three roots.
No split-decomposition algorithm is required from this stage. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Cut
open Pencil Transfer Polynomial

abbrev Leads (m : ℕ) := Table (Fin 3) (AddrV m)
abbrev Emergence (m : ℕ) := Both (Point m) (Leads m)
abbrev Exposer (d m : ℕ) := Code (DenseRaw d m) (Emergence m)

variable {K : Type} [Field K] {m d : ℕ}

def Marked (W : Cells m K) := ∃ i j, defect W i j ≠ 0

/-- Failure of the star compatibility rule (R6). -/
def Breach (E : Fin m → Fin m → Prop) (x y r : Fin m) :=
  ∃ X : Set (Fin m), Star.Spread E X ∧ x ∈ X ∧ y ∉ X ∧ r ∉ X ∧
    (∀ i ∈ X, ¬E y i) ∧ ∃ u ∈ X, ∃ t ∉ X, E y t ∧ ¬(E u t ↔ E u r ∧ E x t)

structure Roots (W : Cells m K) (x y r : Fin m) : Prop where
  xedge : W x r 1 0 ≠ 0
  yedge : W y r 1 0 ≠ 0
  xdef : defect W x y ≠ 0
  ydef : defect W y x ≠ 0
  exposed : Breach (fun i j => W i j 1 0 ≠ 0) x y r

structure Ready (a : Left m K) (C : Mid m K) (b : Right m K) (t : Fin 3 → Fin m) : Prop where
  pairwise : Local a C b (Support.all m)
  active : Active a b (Support.all m)
  prime : Atomic (system pairwise active) Set.univ
  linked : Linked (system pairwise active) Set.univ
  result : (∃ k, Whole (Rect.normal a C b) k) ∨
    Roots (Rect.normal a C b) (t 0) (t 1) (t 2)

def Exposure (a : Left m K) (C : Mid m K) (b : Right m K) (y : Emergence m K) :=
  Witness a C b y.1 ∨ ∃ S, Resolves C (scales y.1) S ∧ a*S*b = 0 ∧
    Ready (moveL C S a) (advance C S) (moveR C S b) y.2

def ExposeCorrect (q : Exposer d m) (w : ℕ) (P : ℕ[X]) :=
  ∀ (K : Type) [Field K] [DecidableEq K] (g : Gauge K) (h : ℕ) (z : Fin d → K)
    (a : Left m K) (C : Mid m K) (b : Right m K), Admissible g h z a C b →
    NoCenter (Rect.normal a C b) → Marked (Rect.normal a C b) →
    ¬Vanishes a C b (Support.all m) 0 →
    Yields g q (normalized z a C b) (Exposure a C b) w (P.eval (h+d+m))

def ExposeSpeed (ε : ℝ) :=
  ∃ (c : ℕ) (D : ℝ) (P : ℕ[X]), 0 < D ∧ ∀ d m : ℕ, 5 ≤ m →
    c*width m ^ 2 ≤ d → ∃ (q : Exposer d m) (w : ℕ), ExposeCorrect q w P ∧
    (w:ℝ) ≤ D*(width m:ℝ)^(5/2+ε)

end Rank2.Internal.Cut
