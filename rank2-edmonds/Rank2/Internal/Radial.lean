import Rank2.Internal.Pure
import Rank2.Internal.Symplectic
import Rank2.Internal.Telescope
import Mathlib.Tactic.Module

/-! Projecting onto either eigenspace reduces the system to a
linear order. The response is determined by the unordered pair
of products over all leaves. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Star
open Cut Transfer Pencil

variable {m : ℕ} {K : Type} [Field K] {i j k : Fin m} {W : Cells m K}
    {D : Frames m K} {h x y : Fin m → K} {z : Col K} {a b c d t : K} {A S : Mid m K}
    {u v : State m K} {M : Mat2 K} {R : Fin m → Fin m → Prop}

structure Radial (A : Mid m K) (k : Fin m) (M : Mat2 K) (a b : K)
    (R : Fin m → Fin m → Prop) : Prop where
  chain : Chain (leaves k) R
  after : ∀ i j, i ≠ k → j ≠ k → i ≠ j → R i j → M * block A i j = a • M
  prior : ∀ i j, i ≠ k → j ≠ k → i ≠ j → R j i → M * block A i j = b • M

def leafset (k : Fin m) := Finset.univ.erase k

@[simp] theorem mem_leaf {k i : Fin m} : i ∈ leafset k ↔ i ≠ k := by simp [leafset]

def factor (A : Mid m K) (y : Fin m → K) (a : K) (i : Fin m) :=
  1 + (a - diag (block A i i))* y i

def accum (A : Mid m K) (y : Fin m → K) (a : K) (k : Fin m) :=
  ∏ i ∈ leafset k, factor A y a i

def proj (M : Mat2 K) (v : State m K) : State m K := fun i => M * v i

theorem Radial.outer (hr : Radial A k M a b R) (hi : i ≠ k)
    (hd : Pure (block A i i)) (v : State m K) (j : Fin m) (hj : j ≠ k) :
    let w := proj M v
    let q := diag (block A i i)
    open scoped Classical in
    M * (block A i j * v j) =
      a • w j + (if R j i then (b-a) • w j else 0) + (if j = i then (q-a) • w i else 0) := by
  classical
  dsimp only [proj]
  by_cases he : j = i
  · subst j
    rw [ite_eq_right (hr.chain.strict _ hi),ite_eq_left rfl,add_zero]
    have hf : M * (block A i i * v i) = diag (block A i i) • (M * v i) := by
      conv_lhs => rw [hd.eq,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul]
    rw [hf]; module
  rw [ite_eq_right he,add_zero,← Matrix.mul_assoc]
  by_cases hji : R j i
  · rw [ite_eq_left hji,hr.prior _ _ hi hj (Ne.symm he) hji,Matrix.smul_mul]; module
  rw [ite_eq_right hji,add_zero,hr.after _ _ hi hj (Ne.symm he)
    ((hr.chain.total _ hi _ hj (Ne.symm he)).mpr hji),Matrix.smul_mul]

theorem sum_omit (hk : v k = 0) : (∑ j, v j) = ∑ j ∈ leafset k, v j := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),hk,zero_add]; rfl

theorem Radial.total (hr : Radial A k M a b R) (hi : i ≠ k)
    (hd : Pure (block A i i)) (hk : v k = 0) :
    let w := proj M v
    M * (∑ j, block A i j * v j) =
      a • (∑ j ∈ leafset k, w j) + before (leafset k) R (fun j => (b-a) • w j) i +
      (diag (block A i i)-a) • w i := by
  classical
  dsimp only
  rw [sum_omit (v := fun j => block A i j * v j) (by rw [hk,Matrix.mul_zero]),Matrix.mul_sum]
  calc
    _ = ∑ j ∈ leafset k, (a • proj M v j + (if R j i then (b-a) • proj M v j else 0) +
        (if j = i then (diag (block A i i)-a) • proj M v i else 0)) :=
      Finset.sum_congr rfl (fun j hj => hr.outer hi hd v j (mem_leaf.mp hj))
    _ = _ := by
      simp only [Finset.sum_add_distrib,← Finset.smul_sum,before,Finset.sum_ite_eq',
        mem_leaf,ite_eq_left hi]

theorem one_step {u z : Col K}
    (h : u = t • (z + (c-a) • u)) :
    (1+(a-c)*t) • (z+(b-a) • u) = (1+(b-c)*t) • z := by
  have he : (1+(a-c)*t) • u = t • z := by
    have hh := congrArg (fun v => v + ((a-c)*t) • u) h
    calc
      _ = u + ((a-c)*t) • u := by module
      _ = _ := hh.trans (by module)
  rw [smul_add,smul_comm _ (b-a),he]
  module

theorem Radial.equal (hr : Radial A k M a b R) (hv : Responds A v y z)
    (hd : ∀ i, i ≠ k → Pure (block A i i)) (hy : y k = 0) :
    accum A y a k • (M*z + b • (M * ∑ j, v j)) =
      accum A y b k • (M*z + a • (M * ∑ j, v j)) := by
  have hk : v k = 0 := by simpa [hy] using hv k
  let w := proj M v
  let Z := M*z + a • (∑ j ∈ leafset k, w j)
  have step (i : Fin m) (hi : i ∈ leafset k) :
      w i = y i • ((Z + before (leafset k) R (fun j => (b-a) • w j) i) +
        (diag (block A i i)-a) • w i) := by
    have hi' := mem_leaf.mp hi
    conv_lhs => rw [show w i = M * v i from rfl,hv i,Matrix.mul_smul,Matrix.mul_add,
      hr.total hi' (hd _ hi') hk]
    simp only [Z,w,add_assoc]
  have ht := hr.chain.telescope (leafset k) (fun i hi => mem_leaf.mp hi)
    (factor A y a) (factor A y b) Z (fun j => (b-a) • w j)
    (fun i hi => one_step (step i hi))
  rw [← Finset.smul_sum] at ht
  have he : Z + (b-a) • (∑ j ∈ leafset k, w j) = M*z + b • (∑ j ∈ leafset k, w j) :=
    by unfold Z; module
  rw [he] at ht
  rw [sum_omit hk,Matrix.mul_sum]
  exact ht

end Rank2.Internal.Star
