import NR15.Tier.SvLocal

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Radius
open NR53 NR53.Wedge NR53.Wedge.Spin Matrix Skew Finset Module Classical
variable {F I : Type} [Field F] [Fintype I] [DecidableEq I]
local notation "V" => I → F
local notation "D" => Ext F (I → F)
local notation "Op" => Ext F (I → F) ≃ₗ[F] Ext F (I → F)
local notation "P" => (I → F) × Dual F (I → F)
local notation "Endo" => Module.End F ((I → F) × Dual F (I → F))
variable {x y : Ext F (I → F)} {u v : (I → F)} {p q r : (I → F) × Dual F (I → F)} {a b c : I} {h : (I → F) →ₗ[F] F}
  {B E : Ext F (I → F) ≃ₗ[F] Ext F (I → F)} {M N : Module.End F ((I → F) × Dual F (I → F))} {s t w : I → ℤ} {l d : ℤ} {A : Form F (I → F)}
  {L J : Set I}

variable {i j k : Dir I} {f : Ext F (I → F) →ₗ[F] F}


theorem Guard.plus (h : Guard M x) (g : Guard N x) : Guard (M+N) x := by
  intro p f e
  rw [LinearMap.add_apply,act_add,h _ _ e,g _ _ e,add_zero]

theorem Guard.zero (x : D) : Guard 0 x := by
  intro p f _
  change act (0:P) x = _
  simp [act]

theorem Guard.scalar (M : Endo) (a : F) (h : Guard M x) : Guard (a • M) x := by
  intro p f w
  rw [LinearMap.smul_apply,act_smul,h _ _ w,smul_zero]

theorem Guard.vacuum (h : Guard M x) :
    (M (firstVec x,0)).2 (firstVec x) = 0 := by
  simpa [act,eval_first] using congrArg vac h.first

def lower (M : Endo) : Endo where
  toFun p := (0,(M (p.1,0)).2)
  map_add' := by
    intro p q
    have e : ((p+q).1,0) = ((p.1,0):P)+(q.1,0) := by simp
    rw [e,map_add]
    simp
  map_smul' := by
    intro c p
    have e : ((c • p).1,0) = c • ((p.1,0):P) := by simp
    rw [e,map_smul];simp

theorem Guard.gen (h : Guard M x) : Guard (lower M) (Wedge.gen F (firstVec x)) := by
  intro p f w
  have a : p.1 = f 1 • firstVec x := by
    ext i
    have k := w (0,coord F i)
    simpa [cPair,act,coord,CliffordAlgebra.contractLeft_ι,Algebra.algebraMap_eq_smul_one,mul_comm]
      using k
  have d : (p.1,0) = f 1 • ((firstVec x,0):P) := by simp [a]
  change act ((0,(M (p.1,0)).2):P) _ = _
  rw [d,map_smul]
  simp [act,CliffordAlgebra.contractLeft_ι,h.vacuum]

theorem kills (a : act (u,0) x = 0) (f : Dual F V) :
    f u • firstVec x = f (firstVec x) • u := by
  have e : Wedge.gen F u * x = 0 := by simpa [act] using a
  have v := congrArg (response f) e
  rw [response_gen,map_zero,← eval_first,sub_eq_zero] at v
  exact v

theorem parallel (a : act (u,0) x = 0) (g : firstVec x ≠ 0) :
    ∃ c : F, u = c • firstVec x := by
  obtain ⟨i,h⟩ := Function.ne_iff.mp g
  have z : (coord F i) (firstVec x) ≠ 0 := h
  refine ⟨((coord F i) (firstVec x))⁻¹ * (coord F i) u,?_⟩
  rw [mul_smul,kills a,inv_smul_smul₀ z]

end NR15.Radius
