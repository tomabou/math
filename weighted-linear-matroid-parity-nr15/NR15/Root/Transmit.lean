import NR15.Root.Cross

/-! Two-probe transfer through a rank-one interface. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Flag
open NR53 NR53.Skew Matrix Finset Schur
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {h : I → I}
  {f g c d a b x y z w p q : I → F} {r s t : F} {i j : I}
  {S T Q U : Finset I}


namespace Cross
variable (u : Cross K S T c d) (l : Flat K S) (m : Flat K T)
include u l m

theorem hit : Hit K (S ∪ T) f g ↔
    ∃ x y, Ray K S c x ∧ Ray K T d y ∧ det f g x y ≠ 0 := by
  constructor
  · intro v
    obtain ⟨x,a,b,n⟩ := l c
    obtain ⟨y,p,q,t⟩ := m d
    have h := v.nonzero (u.left a b) (u.right p q) n t a.1 p.1 u.apart
    refine ⟨x,y,Ray.of_det (z:=y) (f:=f) (g:=g) a b ?_ n,
      Ray.of_det (z:=x) (f:=f) (g:=g) p q ?_ t,h⟩
    · intro z e w r
      exact v.nonzero (u.left e w) (u.right p q) r t e.1 p.1 u.apart
    intro z e w r
    exact v.nonzero (u.right e w) (u.left a b) r n e.1 a.1 u.apart.symm
  rintro ⟨x,y,a,b,h⟩
  exact hit_of_span (fun _ => u.decompose l m a b) h

theorem through : Hit K (S ∪ T) f g ↔
    ∃ x, Ray K S c x ∧ Hit K T d (row f g x) := by
  rw [u.hit l m]
  constructor
  · rintro ⟨x,y,a,b,n⟩
    exact ⟨_,a,b.test.mpr (by rwa [eval])⟩
  rintro ⟨x,a,v⟩
  obtain ⟨y,b,n⟩ := v.ray m
  exact ⟨_,_,a,b,by rwa [← eval]⟩

/-- Response to the first probe with a selected continuation. -/
theorem ray (v : Ray K (S ∪ T) f z) :
    ∃ x y, Ray K S c x ∧ Ray K T d y ∧
      ((f ⬝ᵥ x = 0 ∧ f ⬝ᵥ y ≠ 0 ∧ ∃ t : F, t ≠ 0 ∧ z = t • x) ∨
      (f ⬝ᵥ x ≠ 0 ∧ ∃ t : F, t ≠ 0 ∧ z = t • ((f ⬝ᵥ x) • y - (f ⬝ᵥ y) • x))) := by
  obtain ⟨g,b⟩ := nz_dot v.ne
  obtain ⟨x,y,a,q,r⟩ := (u.hit l m).mp (v.test.mpr b)
  have i := u.left a.rad a.orth
  have j := u.right q.rad q.orth
  refine ⟨x,y,a,q,?_⟩
  by_cases h : f ⬝ᵥ x = 0
  · have d : f ⬝ᵥ y ≠ 0 := fun t => r (by rw [det,h,t,zero_mul,mul_zero,sub_zero])
    obtain ⟨t,e⟩ := v.gen _ i h
    have n : t ≠ 0 := fun c => a.ne (by rw [e,c,zero_smul])
    exact .inl ⟨h,d,t⁻¹,inv_ne_zero n,by rw [e,inv_smul_smul₀ n]⟩
  let o := (f ⬝ᵥ x) • y - (f ⬝ᵥ y) • x
  obtain ⟨t,e⟩ := v.gen o ((j.smul _).sub (i.smul _)) (by
    unfold o; rw [dotProduct_sub,dotProduct_smul,dotProduct_smul,smul_eq_mul,
      smul_eq_mul,mul_comm,sub_self])
  have n : t ≠ 0 := by
    intro w
    have p : g ⬝ᵥ o = 0 := by rw [e,w,zero_smul,dotProduct_zero]
    unfold o at p; rw [dotProduct_sub,dotProduct_smul,dotProduct_smul,smul_eq_mul,
      smul_eq_mul,mul_comm (f ⬝ᵥ y)] at p
    exact r p
  exact .inr ⟨h,t⁻¹,inv_ne_zero n,by change z = t⁻¹ • o; rw [e,inv_smul_smul₀ n]⟩

end Cross

end NR15.Root.Flag
