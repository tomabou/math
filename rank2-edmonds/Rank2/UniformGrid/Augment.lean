import Rank2.GridRank
import Rank2.Priority.Order

/-! An uncompressed projective grid. The block matrix is valid over every
field. Two moving columns per variable suffice, including in characteristic
two. The tag 2 selects the leading columns directly. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.UniformGrid
open Matrix Pencil Grid
variable {n p m : ℕ} {R S K L : Type} [CommRing R] [CommRing S] [Field K] [Field L]

abbrev Side (n m : ℕ) := Fin n ⊕ Line m

def block (a : Data n p m R) (x y : Fin m → R) : Matrix (Side n m) (Side p m) R :=
  Matrix.of fun i j => match i,j with
    | .inl i, .inl j => a.1 i j
    | .inr i, .inl j => -a.2.2 i.1 i.2 j
    | .inl i, .inr j => a.2.1 j.1 i j.2 * y j.1
    | .inr i, .inr j => if i = j then x j.1 else 0

def readout (a : Data n p m R) (c : Word m) :=
  block a (fun i => first R (c i)) (fun i => second R (c i))

def transport (f : R →+* S) (a : Data n p m R) : Data n p m S :=
  (fun i j => f (a.1 i j), fun k i j => f (a.2.1 k i j), fun k i j => f (a.2.2 k i j))

theorem map_block (a : Data n p m R) (f : R →+* S) (x y : Fin m → R) :
    (block a x y).map f = block (transport f a) (f ∘ x) (f ∘ y) := by
  apply Matrix.ext
  rintro (i|i) (j|j) <;> simp [block,transport,apply_ite]
  split <;> simp_all

theorem map_readout (a : Data n p m R) (f : R →+* S) (c : Word m) :
    (readout a c).map f = readout (transport f a) c := by
  unfold readout
  rw [map_block]
  congr 1 <;> funext i
  · by_cases hi : c i = 2 <;> simp [first,hi]
  · by_cases hi : c i = 0 <;> simp [second,hi]

theorem as_blocks (a : Data n p m K) (x y : Fin m → K) :
    block a x y = fromBlocks (base a) (Pencil.u a * scales y) (-Pencil.v a) (scales x) := by
  ext i j
  cases i <;> cases j <;> simp [block,base,u,v,scales,Matrix.mul_diagonal,Matrix.diagonal_apply]
  split <;> simp_all

theorem affine (a : Data n p m K) (y : Fin m → K) :
    (block a (fun _ => 1) y).rank =
      2*m + (base a + Pencil.u a * scales y * Pencil.v a).rank := by
  have h : scales (fun _ : Fin m => (1:K)) = 1 := by simp [scales,Matrix.diagonal_one]
  rw [as_blocks,h,identity_schur,line_size,Nat.mul_comm m]

theorem clear (a : Data n p m K) (x y : Fin m → K) (hx : ∀ i, x i ≠ 0) :
    (block a x y).rank ≤ (block a (fun _ => 1) (fun i => y i/x i)).rank := by
  let D := fromBlocks (1 : Matrix (Fin p) (Fin p) K) 0 0 (scales x)
  have he : scales (fun i => y i / x i) * scales x = scales y := by
    unfold scales
    rw [Matrix.diagonal_mul_diagonal]
    simp [div_mul_cancel₀ _ (hx _)]
  have hh : block a x y = block a (fun _ => 1) (fun i => y i/x i) * D := by
    rw [as_blocks,as_blocks]
    have h : scales (fun _ : Fin m => (1:K)) = 1 := by simp [scales,Matrix.diagonal_one]
    simp [D,h,Matrix.fromBlocks_multiply,Matrix.mul_assoc,he]
  rw [hh]
  exact Matrix.rank_mul_le_left _ _

theorem ordinary_upper (a : Data n p m K) (s : Support m) (x y : Fin m → K)
    (hx : ∀ i, x i ≠ 0) (hy : ∀ i, s i = false → y i = 0) :
    (block a x y).rank ≤ 2*m + Pencil.rank a s := by
  have he : masked s (fun i => y i / x i) = fun i => y i / x i := by
    funext i
    cases hi : s i <;> simp [masked,hi,hy]
  have hh := numeric_le a s (fun i => y i / x i)
  rw [numeric,atPoint_formula,he] at hh
  apply (clear a x y hx).trans
  rw [affine]
  exact Nat.add_le_add_left hh _

section Deformation
open Polynomial

def deform (a : Data n p m K) (x y : Fin m → K) : Matrix (Side n m) (Side p m) K[X] :=
  block (transport C a) (fun i => X + C (x i)) (fun i => C (y i))

theorem deform_zero (a : Data n p m K) (x y : Fin m → K) :
    (deform a x y).map (evalRingHom 0) = block a x y := by
  apply Matrix.ext
  rintro (i|i) (j|j) <;>
    simp [deform,block,transport,evalRingHom,apply_ite]
  split <;> simp_all

theorem upper (a : Data n p m K) (s : Support m) (x y : Fin m → K)
    (hy : ∀ i, s i = false → y i = 0) :
    (block a x y).rank ≤ 2*m + Pencil.rank a s := by
  let F := FractionRing K[X]
  let l : K[X] →+* F := algebraMap K[X] F
  let f := l.comp (C : K →+* K[X])
  rw [← deform_zero]
  apply (specialization_le _ _).trans
  unfold fracRank deform
  rw [map_block,← rank_extend f]
  apply ordinary_upper
  · intro i
    change l (X + C (x i)) ≠ 0
    exact fun he => X_add_C_ne_zero _ ((IsFractionRing.injective K[X] F)
      (he.trans (map_zero l).symm))
  · intro i hi
    simp [hy i hi]

end Deformation

theorem point_upper (a : Data n p m K) (c : Word m) :
    (readout a c).rank ≤ 2*m + Pencil.rank a (active c) := by
  apply upper
  intro i hi
  have h : c i = 0 := by simpa [active] using hi
  simp [h,second]

end Rank2.UniformGrid
