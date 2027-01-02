import NR53.LiftRow

/-! Nonzero responses in a nonempty, singular selected block.
They are ordinary kernel vectors, and the constrained kernel
has no extra scalar direction. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Path
open NR53 NR53.Skew Finset Matrix
variable {F I : Type} [Field F] [Fintype I]
  {K : Matrix I I F} {c x y z : I → F} {b : F}

def Line (K : Matrix I I F) (c x : I → F) := KernelLine (border K c) (cons 0 x)

theorem of_test (a : Alt K) (s : ¬Regular K) (t : Test K c z 0) :
    ∃ x, Line K c x ∧ z ⬝ᵥ x ≠ 0 := by
  obtain ⟨q,x,k,e⟩ := (test_iff a).mp t
  rw [zero_mul,zero_add] at e
  have h : q = 0 := by
    by_contra n
    have r : Test K c 0 1 := (test_iff a).mpr ⟨q,x,k,by simp [n]⟩
    apply s
    intro y u
    have p := r _ ((kernel_eq (x:=y) (b:=c ⬝ᵥ y) (t:=0)).mpr (by simp [u]))
    exact (cons_eq_zero.mp (cons_eq_zero.mp p).2).2
  subst q
  exact ⟨x,k,e⟩

namespace Line
variable (l : Line K c x)
include l

theorem zero : c ⬝ᵥ x = 0 ∧ K *ᵥ x = 0 := by
  simpa only [action,cons_eq_zero,zero_smul,sub_zero] using (show KernelLine _ _ from l).kill

theorem test (a : Alt K) : Test K c z b ↔ z ⬝ᵥ x ≠ 0 := by
  rw [Test,(show KernelLine _ _ from l).test (a.border c),dot_cons,mul_zero,zero_add]

theorem unique (u : c ⬝ᵥ y = 0) (v : K *ᵥ y = b • c) :
    b = 0 ∧ ∃ d : F, y = d • x := by
  have t : border K c *ᵥ cons b y = 0 := by rw [action,u,v,sub_self,cons_zero]
  obtain ⟨d,e⟩ := (show KernelLine _ _ from l).gen _ t
  refine ⟨?_,d,?_⟩
  · simpa using congrFun e none
  exact funext fun i => congrFun e (some i)

end Line

theorem annihilator (u : ∀ y, c ⬝ᵥ y = 0 → z ⬝ᵥ y = 0) : ∃ b : F, z = b • c := by
  classical
  by_cases h : c = 0
  · refine ⟨0,?_⟩
    funext i
    simpa using u (axis F i) (by simp [h])
  obtain ⟨i,n⟩ := Function.ne_iff.mp h
  change c i ≠ 0 at n
  refine ⟨z i / c i,?_⟩
  funext j
  have e := u (c i • axis F j - c j • axis F i) (by
    rw [dotProduct_sub,dotProduct_smul,dotProduct_smul,dot_axis,dot_axis,
      smul_eq_mul,smul_eq_mul,mul_comm,sub_self])
  rw [dotProduct_sub,dotProduct_smul,dotProduct_smul,dot_axis,dot_axis,
    smul_eq_mul,smul_eq_mul,sub_eq_zero] at e
  rw [Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div,eq_div_iff n,mul_comm,e,mul_comm]

end NR15.Root.Path
