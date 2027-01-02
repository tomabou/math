import NR15.DP.Forward

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.DP
open Finset
variable {F : Type} [Field F] {P Q D E R V S : Finset ℕ} {A : Columns F}
    {x y a b c d θ φ f : Col F} {s t : F} {i j : ℕ}

def form (P : Finset ℕ) (a : Col F) (t z : F) (x : Col F) : F :=
  t*z + read P x a

theorem form_add (P : Finset ℕ) (a : Col F) (t z w : F) (x y : Col F) :
    form P a t (z+w) (x+y) = form P a t z x + form P a t w y := by
  simp only [form,read,Pi.add_apply,add_mul,mul_add,sum_add_distrib]
  ring

theorem form_scale (P : Finset ℕ) (a : Col F) (t z r : F) (x : Col F) :
    form P a t (r*z) (r • x) = r * form P a t z x := by
  simp only [form,read,Pi.smul_apply,smul_eq_mul,mul_assoc]
  rw [← mul_sum,mul_left_comm t,mul_add]

theorem form_diff (P : Finset ℕ) (a : Col F) (t z w r : F) (x y : Col F) :
    form P a t (z-r*w) (x-r • y) = form P a t z x - r * form P a t w y := by
  rw [← form_scale]
  unfold form
  rw [read_diff,mul_sub]
  ring

theorem form_in (P : Finset ℕ) (a : Col F) (t z : F) (x : Col F) :
    form P a t z (extend P (fun i => x i.val)) = form P a t z x := by
  unfold form
  rw [read_congr (P:=P) (x:=extend P (fun i => x i.val)) (y:=x) (a:=a) (c:=a) (fun i hi => dite_eq_left hi) (fun _ _ => rfl)]

def panel (P : Finset ℕ) (a : Col F) (t : F) : F × (↥P → F) →ₗ[F] F where
  toFun v := form P a t v.1 (extend P v.2)
  map_add' u v := by
    rw [Prod.fst_add,Prod.snd_add]
    have h : extend P (u.2 + v.2) = extend P u.2 + extend P v.2 := by
      funext i
      simp only [extend,Pi.add_apply]
      split <;> simp
    rw [h,form_add]
  map_smul' c v := by
    rw [Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    have h : extend P (c • v.2) = c • extend P v.2 := by
      funext i
      simp only [extend,Pi.smul_apply,smul_eq_mul]
      split <;> simp
    rw [h,form_scale]
    rfl

theorem inside_surj (h : ∀ (g : Col F) (k : F), ∃ (z : F) (x : Col F),
    (∀ j ∈ P, form P (A j) (f j) z x = g j) ∧ form P a t z x = k) :
    Inside A f a t P := by
  let m : F × (↥P → F) →ₗ[F] F × (↥P → F) := (panel P a t).prod
    (LinearMap.pi (fun j : ↥P => panel P (A j.val) (f j.val)))
  have s : Function.Surjective m := by
    intro y
    obtain ⟨z,x,u,v⟩ := h (extend P y.2) y.1
    refine ⟨(z,fun i => x i.val),Prod.ext ?_ ?_⟩
    · exact (form_in ..).trans v
    funext i
    exact (form_in ..).trans ((u _ i.property).trans (extend_in _ i))
  intro x z u v
  have k : m (z,fun i => x i.val) = 0 := by
    refine Prod.ext ?_ ?_
    · exact (form_in ..).trans v
    funext i
    exact (form_in ..).trans (u _ i.property)
  have e := LinearMap.injective_iff_surjective.mpr s (k.trans (map_zero m).symm)
  exact ⟨congrArg Prod.fst e,fun i hi => congrFun (congrArg Prod.snd e) ⟨i,hi⟩⟩

theorem Inside.separate (h : Inside A f a t P)
    {w z : F} (u : ∀ j ∈ P, form P (A j) (f j) z x = 0)
    (v : ∀ j ∈ P, form P (A j) (f j) w y = 0) (ne : form P a t w y ≠ 0)
    (b : Col F) (s : F) :
    form P b s z x = form P a t z x / form P a t w y * form P b s w y := by
  let r := form P a t z x / form P a t w y
  obtain ⟨h₀,h₁⟩ := h (x-r • y) (z-r*w) (by
    intro j hj
    change form _ _ _ _ _ = _
    rw [form_diff,u _ hj,v _ hj,mul_zero,sub_zero]) (by
    change form _ _ _ _ _ = _
    rw [form_diff,show r * _ = _ from div_mul_cancel₀ _ ne,sub_self])
  apply sub_eq_zero.mp
  rw [← form_diff]
  exact (show form P b s (z-r*w) (x-r • y) = 0 from by rw [form,h₀,h₁.left,mul_zero,add_zero])

end NR15.DP
