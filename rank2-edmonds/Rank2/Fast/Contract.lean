import Rank2.Stage

/-! Interfaces for elementary fast polynomial and equality tasks. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Fast
open Polynomial Run

variable {K : Type} [Field K] {n m d u v w i j k b c h t : ℕ} {g : Gauge K}
    {P Q : ℕ[X]} {ε : ℝ}

def value {c : ℕ} (f : Fin c → K) (x : K) := ∑ i, f i * x^i.val

abbrev Avoid (d n c : ℕ) := Code (Both (Point d) (Table (Fin n) (Point (c+1)))) Scalar

def Avoids (q : Avoid d n c) (w : ℕ) (P : ℕ[X]) :=
  ∀ (K : Type) [Field K] [DecidableEq K] (g : Gauge K) (b h : ℕ) (z : Fin d → K)
    (A : Fin n → Fin (c+1) → K),
    Stage.Alphabet g b z → (∀ i j, height g (A i j) ≤ h) →
    ∃ x : K, Meets (q.run (height g) (z,A)) x w (P.eval (b+n+h)) ∧ x ∈ Set.range z ∧
      ∀ i, (∃ y, value (A i) y ≠ 0) → value (A i) x ≠ 0

def AvoidSpeed (c : ℕ) (ε : ℝ) :=
  ∃ (a : ℕ) (D : ℝ) (P : ℕ[X]), 0 < D ∧
    ∀ d n : ℕ, a*width n ≤ d → ∃ (q : Avoid d n c) (w : ℕ),
      Avoids q w P ∧ (w:ℝ) ≤ D*(width n:ℝ)^(1+ε)

abbrev Separate (d u v : ℕ) := Code (Both (Point d) (Table (Fin u) (Point v))) (Point v)

def Separates (q : Separate d u v) (w : ℕ) (P : ℕ[X]) :=
  ∀ (K : Type) [Field K] [DecidableEq K] (g : Gauge K) (b h : ℕ) (z : Fin d → K)
    (A : Fin u → Fin v → K),
    Stage.Alphabet g b z → (∀ i j, height g (A i j) ≤ h) →
    ∃ x : Fin v → K, Meets (q.run (height g) (z,A)) x w (P.eval (b+u+v+h)) ∧
      (∀ j, x j ∈ Set.range z) ∧ ∀ i, (∃ j, A i j ≠ 0) → ∑ j, A i j * x j ≠ 0

def SeparateSpeed (ε : ℝ) :=
  ∃ (a : ℕ) (D : ℝ) (P : ℕ[X]), 0 < D ∧
    ∀ d u v : ℕ, a*width u ≤ d → ∃ (q : Separate d u v) (w : ℕ),
      Separates q w P ∧ (w:ℝ) ≤ D*(width u:ℝ)^(1+ε)*width v

abbrev Labels (d n : ℕ) := Code (Both (Point d) (Point n)) (Table (Fin n) (Addr (Fin n)))

def LabelsOK (q : Labels d n) (w : ℕ) (P : ℕ[X]) :=
  ∀ (K : Type) [Field K] [DecidableEq K] (g : Gauge K) (b h : ℕ) (z : Fin d → K)
    (x : Fin n → K), Stage.Alphabet g b z → Stage.Bounded g h x →
    ∃ f : Fin n → Fin n, Meets (q.run (height g) (z,x)) f w (P.eval (b+n+h)) ∧
      (∀ i, x (f i) = x i) ∧ ∀ i j, f i = f j ↔ x i = x j

def LabelSpeed (ε : ℝ) :=
  ∃ (a : ℕ) (D : ℝ) (P : ℕ[X]), 0 < D ∧
    ∀ d n : ℕ, a ≤ d → ∃ (q : Labels d n) (w : ℕ),
      LabelsOK q w P ∧ (w:ℝ) ≤ D*(width n:ℝ)^(1+ε)

end Rank2.Fast

