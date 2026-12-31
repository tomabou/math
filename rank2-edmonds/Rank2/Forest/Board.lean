import Rank2.Forest.Memory
import Rank2.Forest.Aligned

/-! Actual columns and the two probe columns in an epoch. One probe
may be refreshed, while the other continues to evaluate saved predicates. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Internal Circuit Duo Transfer

abbrev Channel (p : ℕ) := Fin p ⊕ Bool
abbrev Board (m p : ℕ) (K : Type) := Palette m (Channel p) Unit K

namespace Board
variable {m p : ℕ} {K : Type} [Field K] {C S : Mid m K} {R : EntryTable m p K}
    {v u : Probe p K} {a b : Right m K} {P Q : Board m p K} {x y : Fin m → K}

def live : Channel p := .inr false
def epoch : Channel p := .inr true

def port (t : Bool) : Option (Fin p) → Channel p
  | .none => .inr t
  | .some j => .inl j

def rows (R : EntryTable m p K) (a b : Right m K) : Matrix (Line m) (Channel p) K :=
  Matrix.of fun i j => match j with
    | .inl c => R i c
    | .inr false => a i ()
    | .inr true => b i ()

def assemble (C : Mid m K) (R : EntryTable m p K) (a b : Right m K) : Board m p K :=
  ⟨C,rows R a b,fun _ => 0⟩

def place (C : Mid m K) (R : EntryTable m p K) (v u : Probe p K) : Board m p K :=
  assemble C R (R*v) (R*u)

@[simp] theorem core : (place C R v u).C = C := rfl

@[simp] theorem column (j : Fin p) :
    probe (place C R v u) (.inl j) = actual R j := rfl

@[simp] theorem current : probe (place C R v u) live = R*v := by
  ext i ⟨⟩; rfl

@[simp] theorem start : probe (place C R v u) epoch = R*u := by
  ext i ⟨⟩; rfl

theorem ports (t : Bool) (j : Option (Fin p)) :
    extend (R*(if t then u else v)) (actual R) j = probe (place C R v u) (port t j) := by
  cases t <;> cases j <;> ext i ⟨⟩ <;> rfl

theorem table_shift (C S : Mid m K) (R : EntryTable m p K) (a b : Right m K) :
    moveR C S (rows R a b) = rows (moveR C S R) (moveR C S a) (moveR C S b) := by
  ext i (j|(_|_)) <;> rfl

theorem shift_probe (C S : Mid m K) (R : EntryTable m p K) (v : Probe p K) :
    moveR C S (R*v) = moveR C S R * v := by
  simp only [moveR,Matrix.add_mul,Matrix.mul_assoc]

theorem shifted (C S : Mid m K) (R : EntryTable m p K) (v u : Probe p K) :
    (place C R v u).moved S = place (advance C S) (moveR C S R) v u := by
  unfold place assemble Palette.moved
  rw [table_shift,shift_probe,shift_probe]

theorem extract (h : Aligned (place C R v u) x Q y) :
    ∃ S, Resolves C (Pencil.scales (y-x)) S ∧ Q = place (advance C S) (moveR C S R) v u := by
  obtain ⟨S,hS,rfl⟩ := h
  exact ⟨S,hS,shifted ..⟩

@[simp] theorem size (p : ℕ) : Fintype.card (Channel p) = p+2 := by
  simp [Channel]

@[simp] theorem width (m p : ℕ) :
    Fintype.card (Palette.East m (Channel p)) = m*2+(p+2) := by
  simp [Palette.East,Line]

end Board
end Rank2.Forest
