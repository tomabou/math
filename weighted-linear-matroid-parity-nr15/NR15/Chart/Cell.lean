import NR15.Chart.Mark

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Chart
open NR53 Matrix Finset Skew NR53.Branched
open scoped Classical symmDiff
variable {F : Type} [Field F] {r p h n m : ℕ} {A : Mat F r p}
  {J K V : Selection p} {S T : Selection r}
  {a : Layout p S n} {b : Layout p T m}
  {B C : Matrix (Fin n) (Fin n) F} {D : Matrix (Fin m) (Fin m) F}

open Phys

def det2 (M : Cell F) := M.1 * M.2.2.2 - M.2.1 * M.2.2.1
def transpose (M : Cell F) : Cell F := (M.1,M.2.2.1,M.2.1,M.2.2.2)
def inverse (M : Cell F) : Cell F :=
  (M.2.2.2 / det2 M,-M.2.1 / det2 M,-M.2.2.1 / det2 M,M.1 / det2 M)
def compose (M N : Cell F) : Cell F :=
  (M.1*N.1+M.2.1*N.2.2.1, M.1*N.2.1+M.2.1*N.2.2.2,
    M.2.2.1*N.1+M.2.2.2*N.2.2.1, M.2.2.1*N.2.1+M.2.2.2*N.2.2.2)
def plane (U : Fin p → Cell F) (x : Axis p → F) (i : Axis p) :=
  run (U i.1) (x (i.1,false)) (x (i.1,true)) i.2

variable {M N : Cell F} {U W : Fin p → Cell F}

theorem run_compose (M N : Cell F) (x y : F) (j : Bool) :
    run (compose M N) x y j = run M (run N x y false) (run N x y true) j := by
  cases j <;> simp [compose,run] <;> ring

theorem run_inverse (h : det2 M ≠ 0) (x y : F) (j : Bool) :
    run (inverse M) (run M x y false) (run M x y true) j = if j then y else x := by
  cases j <;> simp only [run,inverse,Bool.false_eq_true,↓reduceIte] <;>
    field_simp <;> unfold det2 <;> ring

theorem inverse_run (h : det2 M ≠ 0) (x y : F) (j : Bool) :
    run M (run (inverse M) x y false) (run (inverse M) x y true) j =
      if j then y else x := by
  cases j <;> simp only [run,inverse,Bool.false_eq_true,↓reduceIte] <;>
    field_simp <;> unfold det2 <;> ring

theorem det2_transpose (M : Cell F) : det2 (transpose M) = det2 M := by
  simp [transpose,det2,mul_comm]

theorem det2_inverse (h : det2 M ≠ 0) : det2 (inverse M) = (det2 M)⁻¹ := by
  change M.2.2.2 / det2 M * (M.1 / det2 M) - (-M.2.1 / det2 M)*(-M.2.2.1 / det2 M) = _
  field_simp
  unfold det2
  ring

theorem inv_transpose (M : Cell F) :
    inverse (transpose M) = transpose (inverse M) := by
  rw [inverse,det2_transpose]; rfl

def mapPlane (u : ∀ i, det2 (U i) ≠ 0) : (Axis p → F) ≃ₗ[F] (Axis p → F) where
  toFun := plane U
  invFun := plane (inverse ∘ U)
  left_inv x := by
    funext ⟨i,b⟩
    change run (inverse (U i)) (run _ _ _ false) (run _ _ _ true) b = _
    rw [run_inverse (u i)]
    cases b <;> rfl
  right_inv x := by
    funext ⟨i,b⟩
    change run (U i) (run (inverse (U i)) _ _ false) (run (inverse (U i)) _ _ true) b = _
    rw [inverse_run (u i)]
    cases b <;> rfl
  map_add' x y := by
    funext ⟨i,b⟩
    cases b <;> simp [plane,run] <;> ring
  map_smul' a x := by
    funext ⟨i,b⟩
    cases b <;> simp [plane,run] <;> ring

theorem plane_stays (U : Fin p → Cell F) : Trace.Stays pairTag (plane U) := by
  rintro ⟨i,b⟩ x h
  simp [plane,run,h (i,false) rfl,h (i,true) rfl]

theorem plane_transpose (W : Fin p → Cell F) (x y : Axis p → F) :
    plane (transpose ∘ W) y ⬝ᵥ x = y ⬝ᵥ plane W x := by
  simp only [dotProduct,Fintype.sum_prod_type,Fintype.sum_bool,plane,Function.comp_apply,
    transpose,run,Bool.false_eq_true,↓reduceIte]
  exact sum_congr rfl fun _ _ => by ring

def axes (u : ∀ i, det2 (U i) ≠ 0) : Change F p where
  vec := mapPlane u
  cov := (mapPlane (U:=transpose ∘ U) (fun i => by rw [Function.comp_apply,det2_transpose]; exact u i)).symm
  goes := plane_stays _
  comes := plane_stays _
  coGoes := plane_stays _
  coComes := plane_stays _
  pairing x y := by
    change plane (inverse ∘ transpose ∘ U) y ⬝ᵥ _ = _
    have k : inverse ∘ transpose ∘ U = transpose ∘ (inverse ∘ U) :=
      funext fun i => inv_transpose _
    rw [k,plane_transpose]
    exact congrArg (y ⬝ᵥ ·) ((mapPlane u).symm_apply_apply x)

theorem Shows.thenUse {d d' : Marks F} {E : Change F p} (h : Shows d E)
    (u : ∀ i, det2 (U i) ≠ 0) (e : ∀ i : Fin p, d' i.val = compose (U i) (d i.val)) :
    Shows d' (E.thenUse (axes u)) := by
  intro x
  change _ = plane U (E.vec x)
  rw [← h x]
  funext i
  exact (congrArg (fun t => run t (x (i.1,false)) (x (i.1,true)) i.2) (e i.1)).trans
    (run_compose ..)

end NR15.Chart
