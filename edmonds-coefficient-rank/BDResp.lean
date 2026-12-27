import BDArray
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Diagonal block responses

An additional determinant makes the cleared vector zero at singular points.
-/

noncomputable section
set_option autoImplicit false
namespace BoundedRank
open Matrix

abbrev Block (d n : ℕ) (F : Type*) := Matrix (Row d n) (Row d n) F
abbrev Point (n : ℕ) (F : Type*) := Fin n → F
abbrev Vec (d h n : ℕ) (F : Type*) := OI.Slots d h n → F

variable {d n h : ℕ} {R S F : Type*}

def square (A : Data d n R) : Block d n R :=
  of fun i j => A (i,j)
def flatMat (M : Block d n R) : Data d n R :=
  fun p => M p.1 p.2

@[simp] lemma square_flatMat (M : Block d n R) : square (flatMat M) = M := rfl
@[simp] lemma flatMat_square (D : Data d n R) : flatMat (square D) = D := rfl

section ring
variable [CommRing R] [CommRing S]

def drive (d : ℕ) (x : Point n R) : Block d n R :=
  diagonal fun i => x i.1

@[simp] lemma drive_zero : drive d (0 : Point n R) = 0 := diagonal_zero
lemma drive_add (x y : Point n R) : drive d (x+y) = drive d x + drive d y :=
  (diagonal_add _ _).symm
lemma drive_smul (t : R) (x : Point n R) : drive d (t • x) = t • drive d x :=
  diagonal_smul _ _

def gate (D : Data d n R) (x : Point n R) : Block d n R :=
  1 - drive d x * square D

@[simp] lemma gate_zero (D : Data d n R) : gate D 0 = 1 := by simp [gate]

def Reg (D : Data d n R) (x : Point n R) : Prop := (gate D x).det ≠ 0

@[simp] lemma reg_zero (D : Data d n R) : Reg D 0 ↔ (1 : R) ≠ 0 := by simp [Reg]

def numer (D : Data d n R) (x : Point n R) : Block d n R :=
  (gate D x).adjugate * drive d x

def slot (c : R) (M : Block d n R) : OI.Slot d n → R
  | none => c
  | some p => M p.1 p.2

def tensor (h : ℕ) (M : Block d n R) : Vec d h n R :=
  fun p => ∏ i, slot 1 M (p i)

def cleared (h : ℕ) (D : Data d n R) (x : Point n R) : Vec d h n R :=
  fun p => (gate D x).det * ∏ i, slot (gate D x).det (numer D x) (p i)

lemma map_drive (f : R →+* S) (x : Point n R) :
    f.mapMatrix (drive d x) = drive d (f ∘ x) := by
  ext i j
  simp only [drive, RingHom.mapMatrix_apply, map_apply, diagonal_apply]
  split <;> simp

lemma map_gate (f : R →+* S) (D : Data d n R) (x : Point n R) :
    f.mapMatrix (gate D x) = gate (f ∘ D) (f ∘ x) := by
  unfold gate
  rw [map_sub, map_one, map_mul, map_drive]
  rfl

lemma map_numer (f : R →+* S) (D : Data d n R) (x : Point n R) :
    f.mapMatrix (numer D x) = numer (f ∘ D) (f ∘ x) := by
  unfold numer
  rw [map_mul, RingHom.map_adjugate, map_gate, map_drive]

lemma map_cleared (f : R →+* S) (D : Data d n R) (x : Point n R) (p : OI.Slots d h n) :
    f (cleared h D x p) = cleared h (f ∘ D) (f ∘ x) p := by
  have H : ∀ a, f (slot (gate D x).det (numer D x) a) =
      slot (gate (f ∘ D) (f ∘ x)).det (numer (f ∘ D) (f ∘ x)) a := by
    rintro (_ | p)
    · simp only [slot, RingHom.map_det, map_gate]
    · change f.mapMatrix (numer D x) p.1 p.2 = _
      rw [map_numer]
      rfl
  simp only [cleared, map_mul, map_prod, H, RingHom.map_det, map_gate]
end ring

section field
variable [Field F] {D : Data d n F} {x : Point n F}

def resp (D : Data d n F) (x : Point n F) : Block d n F :=
  (gate D x)⁻¹ * drive d x

@[simp] lemma resp_zero (D : Data d n F) : resp D 0 = 0 := by simp [resp]

def change (D : Data d n F) (z : Point n F) : Data d n F :=
  flatMat (square D + square D * resp D z * square D)

@[simp] lemma change_zero (D : Data d n F) : change D 0 = D := by simp [change]

lemma Reg.unit (ok : Reg D x) : IsUnit (gate D x).det := isUnit_iff_ne_zero.mpr ok

lemma Reg.equation (ok : Reg D x) : gate D x * resp D x = drive d x :=
  Matrix.mul_nonsing_inv_cancel_left _ _ ok.unit

lemma Reg.unique (ok : Reg D x) {M : Block d n F} (eq : gate D x * M = drive d x) :
    resp D x = M := by
  unfold resp
  rw [← eq, Matrix.nonsing_inv_mul_cancel_left _ _ ok.unit]

lemma Reg.num (ok : Reg D x) : numer D x = (gate D x).det • resp D x := by
  unfold numer
  rw [← ok.equation, ← mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, one_mul]

lemma Reg.cleared_eq (ok : Reg D x) (h : ℕ) :
    cleared h D x = ((gate D x).det ^ (h+1)) • tensor h (resp D x) := by
  have H : ∀ a, slot (gate D x).det (numer D x) a =
      (gate D x).det * slot 1 (resp D x) a := by
    rintro (_ | p)
    · simp [slot]
    · simp [slot, ok.num]
  funext p
  simp only [cleared, tensor, H, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Pi.smul_apply, smul_eq_mul, pow_succ', mul_assoc]

lemma cleared_irreg (bad : ¬Reg D x) (h : ℕ) : cleared h D x = 0 := by
  have hz : (gate D x).det = 0 := not_ne_iff.mp bad
  funext p
  simp [cleared,hz]

end field
end BoundedRank
