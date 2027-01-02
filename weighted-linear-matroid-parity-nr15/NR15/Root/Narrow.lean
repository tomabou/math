import NR15.Root.Components

/-! A hub reached without a full hyperplane may choose its
complementary arm to meet any nonzero incoming functional. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Path
open NR53 NR53.Skew Matrix Finset
variable {F I : Type} [Field F] [Fintype I] [DecidableEq I] {K : Matrix I I F}
  {A : Finset I} {P : Finset I → Prop} {h : I}

def lone (h : I) (x : I → F) := ∀ i, i ≠ h → x i = 0

theorem lone_axis (h : I) : lone h (axis F h) := fun _ e => by simp [axis,e]

theorem narrow_line (c : Bool → F) (m : c false = 0) (n : c true ≠ 0) :
    Line 0 c (axis F false) := by
  constructor
  · intro e
    have k := congrFun e (some false)
    simp [axis] at k
  · rw [action,dot_axis,m,zero_mulVec,zero_smul,sub_zero,cons_zero]
  intro y e
  obtain ⟨a,t,rfl⟩ := split y
  rw [action,cons_eq_zero,zero_mulVec,sub_eq_zero] at e
  have d := congrFun e.2 true
  simp [n,eq_comm] at d
  have g := e.1
  simp [dotProduct,m,n] at g
  refine ⟨t false,?_⟩
  ext (_|(_|_)) <;> simp [axis,Skew.cons,g,d]

theorem narrow (inside : ∀ i ∈ A, ∀ j ∈ A, K i j = 0) (v : h ∈ A)
    (legal : ∀ i ∈ A, i ≠ h → P {h,i}) : Opens K A (lone h) P := by
  rintro z ⟨x,a,m⟩
  have n : z h ≠ 0 := by
    intro e
    apply m
    apply sum_eq_zero
    intro i _
    by_cases q : i = h
    · rw [q,e,zero_mul]
    rw [a _ q,mul_zero]
  refine ⟨_,lone_axis h,by rwa [dot_axis],?_⟩
  rintro d ⟨j,t,r⟩ p
  have b := p _ (lone_axis h)
  rw [dot_axis] at b
  let f := fun i : Bool => if i then j else h
  have mem (i) : f i ∈ A := by cases i <;> simp [f,v,t]
  have y : univ.image f = {h,j} := by ext; simp [f,eq_comm,or_comm]
  have zero : K.submatrix f f = 0 := by ext; exact inside _ (mem _) _ (mem _)
  refine ⟨Bool,inferInstance,f,axis F false,image_subset_iff.mpr (fun i _ => mem i),
    y.symm ▸ legal j t (fun e => r (e.symm ▸ b)),?_,?_,⟨true,r⟩,?_⟩
  · simp [embed,axis,f]
  · rw [zero]
    exact narrow_line _ b r
  intro u e i q
  simp [dotProduct,f,b,r] at e
  simp [embed,f,e,axis,q]

end NR15.Root.Path
