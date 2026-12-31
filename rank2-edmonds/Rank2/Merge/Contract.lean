import Rank2.Stage

/-! Simultaneous preservation of nonzero conditions under Schur
translations. Matrix products are ordered from left to right. An affine
test on one entry can be made a factor, a difference of two path
products uses two tracks, and a conjunction uses rank-one separators. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Merge
open Matrix Transfer Run

variable {K : Type} [Field K] {d c r s u w h b : ℕ} {g : Gauge K}

abbrev Block (s c : ℕ) := Fin s × Fin c
abbrev Slot (u r : ℕ) := Fin u × Fin (r+1) × Fin (r+1)
abbrev Base (s c : ℕ) := Both (Point s) (Mat (Block s c) (Block s c))
abbrev Chart (s c u r : ℕ) := Both (Base s c)
  (Both (Table (Slot u r) Scalar) (Both (Mat (Slot u r) (Block s c))
    (Mat (Block s c) (Slot u r))))

def delta (c : ℕ) (x y : Fin s → K) : Matrix (Block s c) (Block s c) K :=
  diagonal fun i => y i.1-x i.1

def Legal (a : Base s c K) (y : Fin s → K) := regular (Matrix.of a.2) (delta c a.1 y)

def entries (a : Chart s c u r K) (y : Fin s → K) (j : Slot u r) :=
  let (B,Z,P,Q) := a
  Z j + (Matrix.of P * res (Matrix.of B.2) (delta c B.1 y) * Matrix.of Q) j j

def ordered (z : Slot u r → K) : Matrix (Fin (r+1)) (Fin (r+1)) K :=
  ((List.finRange u).map (fun i => Matrix.of fun j k => z (i,j,k))).prod

def Nonzero (z : Slot u r → K) := ordered z 0 0 ≠ 0

def Bounded (g : Gauge K) (h : ℕ) (a : Base s c K) :=
  Stage.Bounded g h a.1 ∧ Small g h (Matrix.of a.2)

def Good (g : Gauge K) (h : ℕ) (a : Chart s c u r K) :=
  Bounded g h a.1 ∧ (∀ j, height g (a.2.1 j) ≤ h) ∧
  Small g h (Matrix.of a.2.2.1) ∧ Small g h (Matrix.of a.2.2.2) ∧ Nonzero a.2.1

def Holds (a : Chart s c u r K) (y : Fin s → K) := Legal a.1 y ∧ Nonzero (entries a y)

abbrev Pair (d s c u r : ℕ) :=
  Code (Both (Point d) (Both (Chart s c u r) (Chart s c u r))) (Point s)
abbrev Many (d s c u : ℕ) := Code (Both (Point d) (Table (Fin u) (Base s c))) (Point s)

open Polynomial

def Merges (q : Pair d s c u r) (w : ℕ) (P : ℕ[X]) :=
  ∀ (K : Type) [Field K] [DecidableEq K] (g : Gauge K) (b h : ℕ) (z : Fin d → K)
    (a a' : Chart s c u r K), Stage.Alphabet g b z → Good g h a → Good g h a' →
    ∃ y, Meets (q.run (height g) (z,a,a')) y w (P.eval (b+h+s+u)) ∧
      (∀ j, y j ∈ Set.range z) ∧ Holds a y ∧ Holds a' y

def Aligns (q : Many d s c u) (w : ℕ) (P : ℕ[X]) :=
  ∀ (K : Type) [Field K] [DecidableEq K] (g : Gauge K) (b h : ℕ) (z : Fin d → K)
    (a : Fin u → Base s c K), Stage.Alphabet g b z → (∀ i, Bounded g h (a i)) →
    ∃ y, Meets (q.run (height g) (z,a)) y w (P.eval (b+h+s+u)) ∧
      (∀ j, y j ∈ Set.range z) ∧ ∀ i, Legal (a i) y

def PairSpeed (c r : ℕ) (ε : ℝ) :=
  ∃ (l : ℕ) (D : ℝ) (P : ℕ[X]), 0 < D ∧ ∀ d s u : ℕ,
    l*width u ≤ d → s ≤ u → ∃ (q : Pair d s c u r) (w : ℕ),
      Merges q w P ∧ (w:ℝ) ≤ D*(width u:ℝ)^(1+ε)*(width s:ℝ)^(5/4+ε)

def ManySpeed (c : ℕ) (ε : ℝ) :=
  ∃ (l : ℕ) (D : ℝ) (P : ℕ[X]), 0 < D ∧ ∀ d s u : ℕ,
    l*width u ≤ d → ∃ (q : Many d s c u) (w : ℕ),
      Aligns q w P ∧ (w:ℝ) ≤ D*(width u:ℝ)^(1+ε)*(width s:ℝ)^(9/4+ε)

end Rank2.Merge

