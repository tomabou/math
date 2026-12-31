import Rank2.Reach.Shift
import Rank2.Reach.Lines

/-! Polynomial representatives of the two moving endpoints. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Reach
open Matrix Transfer Pencil Run Polynomial

variable {m d w : ℕ} {K I J : Type} [Field K]
variable {F : Type} [Field F] {A : Matrix I (Line m) K} {B : Matrix (Line m) (Line m) K}
  {D : Matrix (Line m) J K} {x y : Fin m → K} {s : Support m} {i j : Fin m}
local notation "T" => Line m
open Internal
section Ring
variable {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)

def den (C : Matrix T T R) (x : Fin m → R) := (1-C*scale x).det

def top (C : Matrix T T R) (x : Fin m → R) := scale x * (1-C*scale x).adjugate

def aTop (L : Matrix I T R) (C : Matrix T T R) (x : Fin m → R) :=
  den C x • L + L * top C x * C
def dTop (C : Matrix T T R) (D : Matrix T J R) (x : Fin m → R) :=
  den C x • D + C * top C x * D

theorem den_map (C : Matrix T T R) (x : Fin m → R) :
    f (den C x) = den (C.map f) (f ∘ x) := by
  rw [den,den,RingHom.map_det,RingHom.mapMatrix_apply,
    Matrix.map_sub f (map_sub f),Matrix.map_mul,scale_map,
    Matrix.map_one f (map_zero f) (map_one f)]

theorem top_map (C : Matrix T T R) (x : Fin m → R) :
    (top C x).map f = top (C.map f) (f ∘ x) := by
  have he : (1-C*scale x).adjugate.map f = ((1-C*scale x).map f).adjugate :=
    f.map_adjugate _
  rw [top,top,Matrix.map_mul,he,Matrix.map_sub f (map_sub f),
    Matrix.map_mul,scale_map,Matrix.map_one f (map_zero f) (map_one f)]

theorem smul_map (t : R) (A : Matrix I J R) :
    (t • A).map f = f t • A.map f := by
  ext i j; simp [smul_eq_mul]

theorem aTop_map (L : Matrix I T R) (C : Matrix T T R) (x : Fin m → R) :
    (aTop L C x).map f = aTop (L.map f) (C.map f) (f ∘ x) := by
  simp only [aTop,Matrix.map_add f (map_add f),Matrix.map_mul,top_map,smul_map,den_map]

theorem dTop_map (C : Matrix T T R) (D : Matrix T J R) (x : Fin m → R) :
    (dTop C D x).map f = dTop (C.map f) (D.map f) (f ∘ x) := by
  simp only [dTop,Matrix.map_add f (map_add f),Matrix.map_mul,top_map,smul_map,den_map]

def proj (s : Support m) (R : Type) [CommRing R] : Matrix T T R :=
  diagonal fun i => if s i.1 then 1 else 0

theorem proj_map (s : Support m) : (proj s R).map f = proj s S := by
  ext i j
  by_cases h : i = j
  · subst j
    cases e : s i.1 <;> simp [proj,e]
  · simp [proj,h]

def mixedTop (L : Matrix I T R) (C : Matrix T T R) (D : Matrix T J R)
    (s : Support m) (x y : Fin m → R) :=
  aTop L C x * proj s R * (scale y - scale x) * dTop C D y

theorem mixedTop_map (L : Matrix I T R) (C : Matrix T T R) (D : Matrix T J R)
    (s : Support m) (x y : Fin m → R) :
    (mixedTop L C D s x y).map f =
      mixedTop (L.map f) (C.map f) (D.map f) s (f ∘ x) (f ∘ y) := by
  simp only [mixedTop,Matrix.map_mul,aTop_map,dTop_map,proj_map,Matrix.map_sub f (map_sub f),
    scale_map]
end Ring

theorem den_ne (h : regular B (scales x)) : den B x ≠ 0 :=
  isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp h)

theorem top_value (h : regular B (scales x)) : top B x = den B x • res B (scales x) := by
  have he := (Matrix.isUnit_iff_isUnit_det _).mp h
  have ht : (1-B*scales x).adjugate = den B x • (1-B*scales x)⁻¹ := by
    calc
      _ = (1-B*scales x)⁻¹ * ((1-B*scales x)*(1-B*scales x).adjugate) := by
        rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ he, Matrix.one_mul]
      _ = _ := by rw [Matrix.mul_adjugate,Matrix.mul_smul,Matrix.mul_one]; rfl
  rw [top,scale_field,ht,Matrix.mul_smul,res]

theorem aTop_value (h : regular B (scales x)) (A : Matrix I T K) :
    aTop A B x = den B x • outL A B x := by
  rw [aTop,top_value h,Matrix.mul_smul,Matrix.smul_mul,outL,moveL,smul_add]

theorem dTop_value (h : regular B (scales x)) (D : Matrix T J K) :
    dTop B D x = den B x • inR B D x := by
  rw [dTop,top_value h,Matrix.mul_smul,Matrix.smul_mul,inR,moveR,smul_add]

def mixed (A : Matrix I T K) (B : Matrix T T K) (D : Matrix T J K)
    (s : Support m) (x y : Fin m → K) :=
  outL A B x * mask s K * (scales y - scales x) * inR B D y

theorem mixedTop_zero (hx : regular B (scales x)) (hy : regular B (scales y)) :
    mixedTop A B D s x y = 0 ↔ mixed A B D s x y = 0 := by
  rw [mixedTop,aTop_value hx,dTop_value hy,Matrix.smul_mul,Matrix.smul_mul,
    Matrix.smul_mul,Matrix.mul_smul,smul_eq_zero_iff_right (den_ne hx),
    smul_eq_zero_iff_right (den_ne hy)]
  rfl

end Rank2.Reach
