import NR15.Mouth.PayMap

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Rim

open NR15.Mouth
open NR53 NR53.Front NR15.Ridge NR15.Crown Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k m d t l r b u v o i₀ j₀ : ℕ}
  {a : Deck F n} {i j h : Fin n} {χ : Fin n → Bool} {π : Fin n → ℤ}
  {g c : Fin n → ℕ} {N R : ℕ} {ι : Type*} {T : ι → ℝ}
variable {p : Scale} {S U V : Set (Fin n)}
variable {x : Shear.Chart F} {δ : ℝ} {H D : ℕ}
variable {A B : Grid F} {X Y : ℕ → Fin n → F}
variable {z : Glass F} {f : Mem ℤ} {α : Mem ℕ}
variable {s : Guide F}
open NR15.Mouth
variable {r₀ : Bool}


def useRow (r : Bool) (s : Guide F) (d i : ℕ) :=
  decide (d < s.1.2.2 i) && !(r && member s i d)

def scalar (r : Bool) (s : Guide F) (d i : ℕ) :=
  if r then -topVal s.1 i d else topVal s.1 i d

def rewriteCell (r : Bool) (s : Guide F) (d : ℕ) (A : Grid F) (i j : ℕ) :=
  A i j + scalar r s d i * A (topID s.1 i d) j

def row (r : Bool) (s : Guide F) (b d : ℕ) (A : Grid F) (i : ℕ) :=
  if useRow r s d i then tab 0 b (rewriteCell r s d A i) else A i

def turn (r : Bool) (s : Guide F) (u b d : ℕ) (A : Grid F) : Grid F :=
  tab (fun _ => 0) u (row r s b d A)

def down (s : Guide F) (A : Grid F) (u b : ℕ) :=
  scan A (turn false s u b)

def up (s : Guide F) (A : Grid F) (u b t : ℕ) :=
  scan A (fun k => turn true s u b (Mouth.slot t k))

theorem changed (e : i₀ < u) (y : j₀ < b) (w : useRow r₀ s d i₀) :
    turn r₀ s u b d A i₀ j₀ =
      A i₀ j₀ + scalar r₀ s d i₀ * A (topID s.1 i₀ d) j₀ := by
  rw [turn,tab_in _ _ e,row,ite_eq_left w,tab_in _ _ y];rfl

theorem kept (e : i₀ < u) (w : ¬useRow r₀ s d i₀) :
    turn r₀ s u b d A i₀ = A i₀ := by rw [turn,tab_in _ _ e,row,ite_eq_right w]

theorem positive (w : Reads a g s.1) :
    useRow false s d i.val ↔ d < g i := by simp [useRow,w.level]

theorem negative (w : Sight p a χ g t h s) :
    useRow true s d i.val ↔ d < g i ∧ cut p a g i ≤ d := by
  simp [useRow,w.read.level,w.seen,← Bool.not_eq_true]


end NR15.Rim
