import NR53.DualTest
import NR53.Chart

/-! P.1.3. A change of coordinates supported on the price order
has its inverse supported on the very same order. The proof restricts
to invariant coordinate subspaces, without any choice of row order. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Prices
open Matrix Finset
variable {r e : ℕ} {F : Type} [Field F] {D : Prices r e}
  {M N : Matrix (Fin r) (Fin r) F} {x y z : Fin r}

def before (D : Prices r e) (x y : Fin r) :=
  D.price x + D.dist x y ≤ D.price y

theorem self (D : Prices r e) (x : Fin r) : D.before x x := by simp [before]

theorem before.le (a : D.before x y) : D.price x ≤ D.price y := by
  have h : 0 ≤ D.dist x y := D.nonneg _ _
  unfold before at a
  omega

theorem before.trans (a : D.before x y) (b : D.before y z) : D.before x z := by
  have := D.dist_triangle x y z
  unfold before at *
  omega

def Tri (D : Prices r e) (M : Matrix (Fin r) (Fin r) F) :=
  ∀ x y, M x y ≠ 0 → D.before x y

def cone (F : Type) [Field F] (D : Prices r e) (y : Fin r) :
    Submodule F (Fin r → F) where
  carrier := {v | ∀ x, ¬ D.before x y → v x = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro u v hu hv x b
    exact (congrArg₂ (· + ·) (hu x b) (hv x b)).trans (add_zero _)
  smul_mem' := by
    intro t u hu x b
    simp [hu _ b]

theorem Tri.stable (h : D.Tri M) (y : Fin r) :
    ∀ v ∈ D.cone F y, M.mulVecLin v ∈ D.cone F y := by
  intro v hv x b
  change ∑ z, M x z * v z = 0
  apply sum_eq_zero
  intro z _
  by_cases eq : M x z = 0
  · rw [eq,zero_mul]
  · rw [hv z (fun t => b ((h _ _ eq).trans t)),mul_zero]

theorem Tri.inverse (h : D.Tri M) (reg : IsUnit M) : D.Tri M⁻¹ := by
  intro x y nz
  let f : D.cone F y →ₗ[F] D.cone F y := M.mulVecLin.restrict (h.stable y)
  have inj : Function.Injective f := by
    intro a b eq
    exact Subtype.ext (Matrix.mulVec_injective_of_isUnit reg (congrArg Subtype.val eq))
  have m : Pi.single y 1 ∈ D.cone F y := by
    intro z b
    exact Pi.single_eq_of_ne (show z ≠ y by rintro rfl; exact b (D.self _)) _
  obtain ⟨a,eq⟩ := LinearMap.surjective_of_injective inj ⟨_,m⟩
  have t : M *ᵥ a.val = Pi.single y 1 := congrArg Subtype.val eq
  have l : a.val = (M⁻¹).col y := by
    rw [← Matrix.mulVec_single_one,← t,mulVec_mulVec,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp reg),one_mulVec]
  by_contra b
  exact nz ((congrFun l x).symm.trans (a.property x b))

def diagPart (D : Prices r e) (M : Matrix (Fin r) (Fin r) F) :=
  of fun x y => if D.price x = D.price y then M x y else 0

theorem Tri.det (h : D.Tri M) : (D.diagPart M).det = M.det := by
  rw [det_apply,det_apply]
  apply sum_congr rfl
  intro f _
  congr 1
  by_cases all : ∀ x, M (f x) x ≠ 0
  · apply prod_congr rfl
    intro x _
    have eq : D.price (f x) = D.price x := by
      by_contra ne
      have lt : ∑ i, D.price (f i) < ∑ i, D.price i :=
        sum_lt_sum (fun i _ => (h _ _ (all i)).le)
          ⟨x,mem_univ _,lt_of_le_of_ne (h _ _ (all x)).le ne⟩
      exact lt.ne (Equiv.sum_comp f D.price)
    simp [diagPart,eq]
  · push Not at all
    obtain ⟨i,hi⟩ := all
    rw [prod_eq_zero (mem_univ i) (by simp [diagPart,hi]),prod_eq_zero (f := fun j => M (f j) j) (mem_univ i) hi]

theorem Tri.unit (h : D.Tri M) : IsUnit M ↔ IsUnit (D.diagPart M) := by
  rw [Matrix.isUnit_iff_isUnit_det,Matrix.isUnit_iff_isUnit_det,h.det]

end NR53.Prices
