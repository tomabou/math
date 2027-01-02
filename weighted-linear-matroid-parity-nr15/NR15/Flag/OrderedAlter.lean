import NR15.Flag.OrderedReplace

/-! Comparing two normalized representatives of the same row
identifies their correction directions at the current prefix. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered
open NR53 NR15.Tier Finset Submodule Module
open scoped Classical
variable {F J M V K I D : Type} [Field F] [LinearOrder K]
  [AddCommGroup M] [Module F M] [AddCommGroup V] [Module F V]
  {v : I → V} {key : I → K} {i : I} {x y z : V}
  {P W : Submodule F V}
variable [DecidableEq D]
  {real : Finset D → V → Prop} {label : I → Finset D} {rank : I → ℕ}
  {blank : I} {B : Finset D}
variable {A : Type} {ord : A → A → Prop} {raw : A → V}
   {src : I → A} {w : I → V}


theorem Leads.normalized (h : Leads P x y) (e : Dual F V)
    (k : P ≤ LinearMap.ker e) (a : e x = 1) (b : e y = 1) :
    x - y ∈ P := by
  obtain ⟨t,_,g⟩ := h
  have m : e (x - t • y) = 0 := k g
  rw [map_sub,a,map_smul,b,smul_eq_mul,mul_one,sub_eq_zero] at m
  rwa [← m,one_smul] at g

theorem Leads.affine {a b : F} (f : Leads P (z + a • x) (z + b • y))
    (e : Dual F V) (k : P ≤ LinearMap.ker e) (q : e z = 1) (m : e x = 0)
    (n : e y = 0) (d : a ≠ 0) (g : b ≠ 0) : Leads P x y := by
  have p := f.normalized e k (by simp [q,m]) (by simp [q,n])
  rw [add_sub_add_left_eq_sub] at p
  refine ⟨a⁻¹*b,mul_ne_zero (inv_ne_zero d) g,?_⟩
  simpa only [smul_sub,smul_smul,inv_mul_cancel₀ d,one_smul] using P.smul_mem a⁻¹ p

theorem Leads.bare {a : F} (f : Leads P (z + a • x) z)
    (e : Dual F V) (k : P ≤ LinearMap.ker e) (q : e z = 1) (m : e x = 0)
    (d : a ≠ 0) : x ∈ P := by
  have p := f.normalized e k (by simp [q,m]) q
  rw [add_sub_cancel_left] at p
  simpa only [inv_smul_smul₀ d] using P.smul_mem a⁻¹ p

end NR15.Flag.Ordered

