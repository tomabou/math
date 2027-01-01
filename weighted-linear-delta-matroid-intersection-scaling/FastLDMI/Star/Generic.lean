import FastLDMI.Star.Fraction
import FastLDMI.Star.Hyperplane

/-!
# A generic system over the given field

The inverses used in the proof are regular at the origin. This includes
the block diagonal map for the components discovered *after* computing
the generic interactions.
-/

open Matrix LDMI Finset
open scoped Matrix Classical
namespace FastLDMI.Star.Generic
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {hub : V → V} {B : Square V K} {c : V → K}

omit [Fintype V] [DecidableEq V] in
theorem inject : Function.Injective (embed V K) := IsFractionRing.injective _ _

theorem map_cell {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (A : Matrix V V R) (i j : V) : f.mapMatrix A i j = f (A i j) := rfl

theorem mapJ {F : Type} [Field F] (f : K →+* F) (hub : V → V) (i : V) :
    f.mapMatrix (J K hub i) = J F hub i := by
  ext j k
  simp only [map_cell,J,Matrix.sub_apply,vecMulVec_apply,delta,map_sub,map_mul]
  split_ifs <;> simp

def polyPencil (K : Type) [Field K] (hub : V → V) : Square V (Poly V K) :=
  ∑ i, (MvPolynomial.X i : Poly V K) • ((J K hub i).map MvPolynomial.C)

def atOrigin (V K : Type) [Field K] : Poly V K →+* K := MvPolynomial.eval (fun _ => 0)

theorem polyPencil_zero (hub : V → V) :
    (atOrigin V K).mapMatrix (polyPencil K hub) = 0 := by
  ext i j
  simp [polyPencil,map_cell,Matrix.sum_apply,atOrigin]

theorem polyPencil_map (hub : V → V) :
    (embed V K).mapMatrix (polyPencil K hub) = pencil hub (X K) := by
  ext i j
  simp only [polyPencil,map_cell,Matrix.sum_apply,Matrix.smul_apply,
    smul_eq_mul,map_sum,map_mul,Matrix.map_apply,pencil,X]
  refine sum_congr rfl fun k _ => ?_
  have q := congrArg (fun A : Square V (Fn V K) => A i j) (mapJ (incl V K) hub k)
  exact congrArg (_ * ·) q

def D (hub : V → V) (B : Square V K) : Square V (Poly V K) :=
  1 - polyPencil K hub * MvPolynomial.C.mapMatrix B

theorem D_zero (hub : V → V) (B : Square V K) :
    (atOrigin V K).mapMatrix (D hub B) = 1 := by
  rw [D,map_sub,map_one,map_mul,polyPencil_zero,zero_mul,sub_zero]

theorem D_map (hub : V → V) (B : Square V K) :
    (embed V K).mapMatrix (D hub B) =
      1 - pencil hub (X K) * (incl V K).mapMatrix B := by
  rw [D,map_sub,map_one,map_mul,polyPencil_map]; rfl

theorem regular {A : Square V (Poly V K)} (e : (atOrigin V K).mapMatrix A = 1) :
    IsUnit ((embed V K).mapMatrix A).det := by
  rw [← RingHom.map_det,isUnit_iff_ne_zero]
  intro bad
  have eq := inject (bad.trans (map_zero (embed V K)).symm)
  have t := congrArg (atOrigin V K) eq
  rw [RingHom.map_det,e,det_one,map_zero] at t
  exact one_ne_zero t

theorem alt_lift (alt : Alt B) : Alt ((incl V K).mapMatrix B) := by
  constructor
  · intro i; rw [map_cell,alt.diag,map_zero]
  · intro i j; rw [map_cell,map_cell,alt.skew,map_neg]

def build (fix : ∀ i, hub (hub i) = hub i) (alt : Alt B) (c : V → K) : System V (Fn V K) where
  hub := hub
  fixed := fix
  B := (incl V K).mapMatrix B
  alt := alt_lift alt
  z := X K
  c := fun i => incl V K (c i)
  M := ((embed V K).mapMatrix (D hub B))⁻¹
  left := by rw [← D_map]; exact mul_nonsing_inv _ (regular (D_zero _ _))
  right := by rw [← D_map]; exact nonsing_inv_mul _ (regular (D_zero _ _))

def parameters (fix : ∀ i, hub (hub i) = hub i) (alt : Alt B) (c : V → K) :
    Parameters (build fix alt c) where
  diff := diff
  dz := diff_X
  dc i := funext fun _ => diff_const i _
  dB i := Matrix.ext fun _ _ => diff_const i _


def num (S : System V (Fn V K)) (A : Square V (Poly V K)) : Square V (Poly V K) :=
  Matrix.of fun i j =>
    if S.Hot i then (if S.Near i j then A.adjugate i j else 0)
    else A.det * (1 : Square V (Poly V K)) i j

theorem num_zero (S : System V (Fn V K)) {A : Square V (Poly V K)}
    (e : (atOrigin V K).mapMatrix A = 1) :
    (atOrigin V K).mapMatrix (num S A) = 1 := by
  have q := (atOrigin V K).map_adjugate A
  rw [e,adjugate_one] at q
  have f := (atOrigin V K).map_det A
  rw [e,det_one] at f
  ext i j
  have v := congrArg (fun T : Matrix V V K => T i j) q
  dsimp only [map_cell] at v
  rw [map_cell,num,Matrix.of_apply]
  split
  · split
    · exact v
    · rename_i h
      have ne : i ≠ j := by rintro rfl; exact h (.star rfl)
      simp [ne]
  · rw [map_mul,f,one_mul]
    simp [one_apply,apply_ite]

theorem num_map {S : System V (Fn V K)} {A : Square V (Poly V K)}
    (e : (embed V K).mapMatrix A * S.M = 1) :
    (embed V K).mapMatrix (num S A) = embed V K A.det • S.H := by
  have q : (embed V K).mapMatrix A.adjugate = embed V K A.det • S.M := by
    rw [RingHom.map_adjugate,RingHom.map_det]
    calc
      _ = ((embed V K).mapMatrix A).adjugate * (((embed V K).mapMatrix A) * S.M) := by
        rw [e,Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc,adjugate_mul,Matrix.smul_mul,Matrix.one_mul]
  ext i j
  have v := congrArg (fun T : Square V (Fn V K) => T i j) q
  dsimp only [map_cell,Matrix.smul_apply,smul_eq_mul] at v
  rw [map_cell,num,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,System.H,Matrix.of_apply]
  split
  · split
    · exact v
    · simp
  · by_cases h : i = j <;> simp [one_apply,h]


theorem unit_H (fix : ∀ i, hub (hub i) = hub i) (alt : Alt B) (c : V → K) :
    IsUnit (build fix alt c).H.det := by
  let S := build fix alt c
  have e : (embed V K).mapMatrix (D hub B) * S.M = 1 := by
    rw [D_map]; exact S.left
  have z := regular (num_zero S (D_zero hub B))
  rw [num_map e,det_smul,isUnit_iff_ne_zero,mul_ne_zero_iff] at z
  exact isUnit_iff_ne_zero.mpr z.2

def blocks (fix : ∀ i, hub (hub i) = hub i) (alt : Alt B) (c : V → K) :
    (build fix alt c).Blocks where
  N := (build fix alt c).H⁻¹
  left := nonsing_inv_mul _ (unit_H fix alt c)
  right := mul_nonsing_inv _ (unit_H fix alt c)

theorem constant (fix : ∀ i, hub (hub i) = hub i) (alt : Alt B) (c v : V → K)
    (i : V) :
    ((parameters fix alt c).diff i).vec (fun j => incl V K (v j)) = 0 :=
  funext fun _ => diff_const i _

end
end FastLDMI.Star.Generic
