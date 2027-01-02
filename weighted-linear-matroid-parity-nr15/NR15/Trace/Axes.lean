import NR15.Trace.Pivot

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Trace
open NR53 NR53.Phys Matrix Finset Skew Classical
variable {F I V E : Type} [Field F] [Fintype I] [Fintype V] [Fintype E]
  [DecidableEq I] [DecidableEq V] {A B C : Matrix I I F} {c x y : I → F}
  {j : I} {p s : I → ℤ} {a : I → I} {d : ℕ}
  {D : Trail V} {i k : I}
  {w : I → ℤ} {root : I → I} {m : V → F}
  {M : Matrix I I F → Matrix I I F} {T : Board F I E V}

/-! Local changes of coordinates, with the transformation of test rows
retained alongside the primal transformation. The roots are pair IDs. -/
def Stays (root : I → I) (f : (I → F) → (I → F)) :=
  ∀ i x, (∀ k, root k = root i → x k = 0) → f x i = 0

structure Axes (F : Type) [Field F] (root : I → I) where
  vec : (I → F) ≃ₗ[F] (I → F)
  cov : (I → F) ≃ₗ[F] (I → F)
  pairing : ∀ x y, cov y ⬝ᵥ vec x = y ⬝ᵥ x
  goes : Stays root vec
  comes : Stays root vec.symm
  coGoes : Stays root cov
  coComes : Stays root cov.symm

theorem Stays.chain {f g : (I → F) → I → F} (u : Stays root f) (v : Stays root g) :
    Stays root (fun x => g (f x)) :=
  fun i x h => v i (f x) fun k t => u k x fun _j a => h _ (a.trans t)

def Axes.one (F : Type) [Field F] (root : I → I) : Axes F root :=
  ⟨.refl _ _,.refl _ _,fun _ _ => rfl,fun i _ h => h i rfl,fun i _ h => h i rfl,
    fun i _ h => h i rfl,fun i _ h => h i rfl⟩

def Axes.thenUse (U V : Axes F root) : Axes F root where
  vec := U.vec.trans V.vec
  cov := U.cov.trans V.cov
  pairing := fun x y => (V.pairing _ _).trans (U.pairing x y)
  goes := U.goes.chain V.goes
  comes := V.comes.chain U.comes
  coGoes := U.coGoes.chain V.coGoes
  coComes := V.coComes.chain U.coComes

def Axes.inv (U : Axes F root) : Axes F root :=
  ⟨U.vec.symm,U.cov.symm,fun x y => by
    simpa only [LinearEquiv.apply_symm_apply] using (
      (U.pairing (U.vec.symm x) (U.cov.symm y)).symm),
    U.comes,U.goes,U.coComes,U.coGoes⟩

theorem shear_undo (u : c j = 0) (x : I → F) :
    shear j (-c) (shear j c x) = x := by
  simp [shear,neg_dotProduct,dotProduct_add,dotProduct_smul,dot_axis,u]

theorem dual_undo (u : c j = 0) (y : I → F) :
    dual j (-c) (dual j c y) = y := by
  simp [dual,u]

def shearEquiv (u : c j = 0) : (I → F) ≃ₗ[F] (I → F) where
  toFun := shear j c
  invFun := shear j (-c)
  left_inv := shear_undo u
  right_inv := fun x => by simpa only [neg_neg] using (
    shear_undo (c:=-c) (j:=j) (by simp [u]) x)
  map_add' x y := by simp only [shear,dotProduct_add,add_smul]; abel
  map_smul' r x := by simp [shear,dotProduct_smul,smul_add,mul_smul]

def dualEquiv (u : c j = 0) : (I → F) ≃ₗ[F] (I → F) where
  toFun := dual j c
  invFun := dual j (-c)
  left_inv := dual_undo u
  right_inv := fun x => by simpa only [neg_neg] using (
    dual_undo (c:=-c) (j:=j) (by simp [u]) x)
  map_add' x y := by simp only [dual,Pi.add_apply,add_smul]; abel
  map_smul' r x := by simp [dual,smul_sub,mul_smul]

theorem shear_stays (h : ∀ i, c i ≠ 0 → root i = root j) : Stays root (shear j c) := by
  intro i x s
  rw [shear_at,s i rfl,zero_add]
  split
  next b =>
    subst i
    apply sum_eq_zero
    intro i _
    by_cases g : c i = 0
    · rw [g,zero_mul]
    rw [s _ (h _ g),mul_zero]
  rfl

theorem dual_stays (h : ∀ i, c i ≠ 0 → root i = root j) : Stays root (dual j c) := by
  intro i x s
  rw [dual_at,s i rfl]
  by_cases g : c i = 0
  · rw [g,mul_zero,sub_zero]
  rw [s _ (h _ g).symm,zero_mul,sub_zero]

def turn (u : c j = 0) (h : ∀ i, c i ≠ 0 → root i = root j) : Axes F root where
  vec := shearEquiv u
  cov := dualEquiv u
  goes := shear_stays h
  comes := shear_stays (c:=-c) (j:=j) (fun i q => h i (neg_ne_zero.mp q))
  coGoes := dual_stays h
  coComes := dual_stays (c:=-c) (j:=j) (fun i q => h i (neg_ne_zero.mp q))
  pairing x y := by
    change dual j c y ⬝ᵥ shear j c x = _
    simp only [dual,shear,sub_dotProduct,dotProduct_add,dotProduct_smul,dot_axis,u,Pi.sub_apply,Pi.smul_apply,
      smul_dotProduct,smul_eq_mul]
    ring

end NR15.Trace
