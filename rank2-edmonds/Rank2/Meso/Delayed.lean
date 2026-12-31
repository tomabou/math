import Rank2.Online.Address
import Rank2.Meso.Phase
import Rank2.Meso.Shift
import Rank2.Forest.Depot
import Rank2.Forest.Board

/-! Shared state for deferred low-rank corrections of the left, middle and right transfer tables. Widths count sites, so a correction of width a has 2a coordinates. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Meso
open Matrix Run Code Pencil Polynomial

open Forest Internal Transfer Forest.Stripe Forest.Circuit

namespace Delay

variable {m n p a b d s t w H h h₀ c : ℕ} {K : Type} [Field K] [DecidableEq K]
    {g : Gauge K} {L : Matrix (Fin n) (Line m) K} {C S : Mid m K}
    {R : EntryTable m p K} {v u : Probe p K} {x y : Fin m → K}
    {σ : Fin s ↪ Fin m} {ε D : ℝ} {P : ℕ[X]}

abbrev Change (m n p a : ℕ) : Wire :=
  Both (Mat (Fin n) (Line a)) (Both (Mat (Line m) (Line a))
    (Both (Mat (Line a) (Line m)) (Mat (Line a) (Fin p))))

abbrev Held (m n p a : ℕ) := Both (Tables n p m) (Change m n p a)

abbrev DeskInput (m n p a : ℕ) := Both (Held m n p a)
  (Both (Point m) (Both (Mat (Line m) Unit) (Mat (Line m) Unit)))

abbrev Trial (m n p a : ℕ) := Both (Held m n p a) (Both (Point m) (Point m))

structure Dense (g : Gauge K) (h : ℕ) (L : Matrix (Fin n) (Line m) K)
    (C : Mid m K) (R : EntryTable m p K) : Prop where
  left : Small g h L
  core : Small g h C
  right : Small g h R

structure Base (g : Gauge K) (h : ℕ) (A : Held m n p a K)
    (L : Matrix (Fin n) (Line m) K) (C : Mid m K) (R : EntryTable m p K) : Prop where
  dense : Dense g h A.1.1 A.1.2.1 A.1.2.2
  factors : Low g h (Change m n p a) A.2
  left : L = Matrix.of A.1.1 + Matrix.of A.2.1 * Matrix.of A.2.2.2.1
  core : C = Matrix.of A.1.2.1 + Matrix.of A.2.2.1 * Matrix.of A.2.2.2.1
  right : R = Matrix.of A.1.2.2 + Matrix.of A.2.2.1 * Matrix.of A.2.2.2.2

variable {A : Held m n p a K} {F : Change m n p s K}

omit [DecidableEq K] in
theorem Dense.mono (ha : Dense g h L C R) (hh : h ≤ h₀) : Dense g h₀ L C R :=
  ⟨ha.left.mono hh,ha.core.mono hh,ha.right.mono hh⟩

omit [DecidableEq K] in
theorem Base.mono (ha : Base g h A L C R) (hh : h ≤ h₀) : Base g h₀ A L C R :=
  ⟨ha.dense.mono hh,ha.factors.mono hh,ha.left,ha.core,ha.right⟩

def factors (L : Matrix (Fin n) (Line m) K) (C : Mid m K) (R : EntryTable m p K)
    (σ : Fin s ↪ Fin m) (T : Mid s K) : Change m n p s K :=
  let e := Bundle.atLine σ
  (L.submatrix id e * T, C.submatrix id e * T, C.submatrix e id, R.submatrix e id)

structure Applied (L : Matrix (Fin n) (Line m) K) (C : Mid m K) (R : EntryTable m p K)
    (S : Mid m K) (σ : Fin s ↪ Fin m) (x y : Fin m → K) (F : Change m n p s K) : Prop where
  fromStrip : ∃ T, Resolves (Bundle.subB σ C) (scales ((y-x) ∘ σ)) T ∧ F = factors L C R σ T
  left : Matrix.of F.1 * Matrix.of F.2.2.1 = L*S*C
  core : Matrix.of F.2.1 * Matrix.of F.2.2.1 = C*S*C
  right : Matrix.of F.2.1 * Matrix.of F.2.2.2 = C*S*R

structure Room (m n p b d w H : ℕ) : Prop where
  west : n ≤ 4*width m
  east : p ≤ 4*width m
  pos : 0 < d
  depth : d ≤ b
  narrow : b ≤ width m
  mul : Envelope (8*width m) (8*b) (8*d) w H

def getW (c d w s : ℕ) := c * steps d s * w

def partW (D ε : ℝ) (b s : ℕ) :=
  ⌈D*((b:ℝ)+width s)*(width s:ℝ)^(5/4+ε)⌉₊

def shiftW (D ε : ℝ) (c d w m s : ℕ) :=
  getW c d w s + ⌈D*(width m:ℝ)*(width s:ℝ)^(5/4+ε)⌉₊

def applyW (c b w s : ℕ) := c * steps b s * w

structure Handler (m n p a : ℕ) where
  depot : Depot (DeskInput m n p a) m (Channel p) Unit
  left : ∀ (I : Type) [Fintype I] [Online.Address I], (I → Line m) → Code (Held m n p a) (Mat (Fin n) I)
  core : ∀ (I : Type) [Fintype I] [Online.Address I], (I → Line m) → Code (Held m n p a) (Mat (Line m) I)
  right : ∀ (I : Type) [Fintype I] [Online.Address I], (I → Fin p) → Code (Held m n p a) (Mat (Line m) I)
  part : ∀ (_s : ℕ) (I J : Type) [Fintype I] [Fintype J] [Online.Address I] [Online.Address J],
    (I → Line m) → (J → Line m) → Code (Held m n p a) (Mat I J)
  shift : ∀ (s : ℕ), (Fin s ↪ Fin m) → Code (Trial m n p a) (Both Flag (Change m n p s))

end Delay
end Rank2.Meso
