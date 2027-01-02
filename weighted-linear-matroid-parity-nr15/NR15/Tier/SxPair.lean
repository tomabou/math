import NR53.Oriented
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Petal
open NR53 Matrix Finset Classical Skew Skew.Hubs
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I] [Fintype U]
  {D : Family F I U} {R : Hubs D H} {E : R.Resolution} {g : Guide E}
  {x v : I → F} {i j k l h : I} {r : H} {a b : F} {color : I → Bool}


structure Twin (R : Hubs D H) (i j : I) : Prop where
  left : R.hub (R.ofAxis i) = i
  right : R.ofAxis j = R.ofAxis i
  diff : i ≠ j
  only : ∀ k, R.ofAxis k = R.ofAxis i → k = i ∨ k = j

theorem Twin.edges (t : Twin R i j) (a b : F) (u : U) (x : I → F)
    (q : a * x i + b * x j = 0) :
    a * (D.J u *ᵥ x) j - b * (D.J u *ᵥ x) i = 0 := by
  by_cases e : R.ofAxis i = R.tag u
  · have g : R.hub (R.tag u) = i := by rw [← e,t.left]
    have d : R.tip u ≠ i := fun w => R.diff u (w.trans g.symm)
    have p := (t.only _ (show R.ofAxis (R.tip u) = R.ofAxis i from e.symm)).resolve_left d
    simpa [R.act,g,p,axis,t.diff,t.diff.symm] using q
  have r : R.ofAxis j ≠ R.tag u := by rw [t.right];exact e
  rw [R.on_tag e,R.on_tag r,mul_zero,mul_zero,sub_zero]

theorem Twin.family [Infinite F] (t : Twin R i j) (m : ∀ y ∈ R.W univ D.c,
    a * (D.c i + (D.B *ᵥ y) i) + b * (D.c j + (D.B *ᵥ y) j) = 0)
    (u : x ∈ R.W univ D.c) : a * x j - b * x i = 0 := by
  let z := a • axis F j - b • axis F i
  have eval (v : I → F) : z ⬝ᵥ v = a * v j - b * v i := by
    rw [show z = a • axis F j - b • axis F i from rfl,sub_dotProduct,smul_dotProduct,
      smul_dotProduct,axis_dot,axis_dot,smul_eq_mul,smul_eq_mul]
  rw [← eval]
  apply u z
  rw [R.all_blocks]
  intro κ w
  have g : D.out κ ∈ R.W univ D.c := fun _ f => (R.all_blocks _).mp f κ w
  have q : a * D.row κ i + b * D.row κ j = 0 := m _ g
  have eq : D.out κ = D.L κ *ᵥ D.row κ := w.good.response _
  rw [eq,Family.L,Family.part,sum_mulVec,dotProduct_sum]
  apply sum_eq_zero
  intro r _
  rw [smul_mulVec,dotProduct_smul,eval,t.edges _ _ _ _ q,smul_zero]

end NR15.Petal
