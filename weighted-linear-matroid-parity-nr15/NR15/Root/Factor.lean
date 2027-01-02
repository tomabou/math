import NR15.Root.Schur

/-! The low-dimensional two-factor representation of WE4. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Schur
open NR53 NR53.Skew Matrix Finset
variable {F I : Type} [Field F] [Fintype I] [DecidableEq I]
  {A B C : Matrix I I F} {Q R S T : Finset I} {x y z : I → F}

def left (A : Matrix I I F) (Q : Finset I) : Matrix I ↥Q F :=
  cols A Q * (block A Q)⁻¹

def residual (A : Matrix I I F) (Q : Finset I) : Matrix I I F :=
  A - left A Q * rows A Q

theorem canonical (a : Nonsingular A Q) (s : Disjoint Q S) :
    Eliminated A Q (residual A Q) S := by
  have reg := nonsingular_iff.mp a
  have z := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (regular_iff.mp reg))
  refine ⟨s,a,?_⟩
  intro y _
  let u := -((block A Q)⁻¹ *ᵥ (rows A Q *ᵥ y))
  have eq : block A Q *ᵥ u = -(cut Q (A *ᵥ y)) := by
    unfold u
    rw [mulVec_neg,mulVec_mulVec,z,one_mulVec]
    rfl
  let x := extend Q u
  have v : On Q x := extend_on _ _
  have ux : cut Q x = u := cut_extend _ _
  refine ⟨x,v,?_,?_⟩
  · have e := v.block_mul A
    rw [ux,eq] at e
    intro i hi
    have e' : (A *ᵥ x) i = -(A *ᵥ y) i := congrFun e ⟨i,hi⟩
    rw [mulVec_add,Pi.add_apply,e',add_neg_cancel]
  intro i _
  rw [mulVec_add,v.mul,ux,residual,sub_mulVec,left,
    ← mulVec_mulVec,← mulVec_mulVec,sub_eq_add_neg]
  simp only [u,mulVec_neg]

theorem Eliminated.unique (a : Eliminated A Q B S) (b : Eliminated A Q C S)
    {i j : I} (hi : i ∈ S) (hj : j ∈ S) : B i j = C i j := by
  let y : I → F := Pi.single j (1:F)
  have v : On S y := On.single hj _
  obtain ⟨x,hx,k,l⟩ := a.lift y v
  obtain ⟨z,hz,m,n⟩ := b.lift y v
  have eq : x = z := by
    apply sub_eq_zero.mp
    apply a.regular _ (hx.sub hz)
    intro t ht
    rw [show x-z = (y+x)-(y+z) by abel,mulVec_sub,Pi.sub_apply,k t ht,m t ht,sub_zero]
  rw [eq] at l
  have e := (l i hi).symm.trans (n i hi)
  simpa [y,mulVec_single] using e

theorem Eliminated.factor (a : Eliminated A Q B S)
    {i j : I} (hi : i ∈ S) (hj : j ∈ S) :
    B i j = A i j - (left A Q * rows A Q) i j :=
  a.unique (canonical a.regular a.away) hi hj

theorem Eliminated.value (a : Eliminated A Q B S)
    {i j : I} (hi : i ∈ S) (hj : j ∈ S) :
    B i j = A i j - ∑ l : ↥Q, (∑ k : ↥Q, A i k * (block A Q)⁻¹ k l) * A l j := by
  rw [a.factor hi hj,Matrix.mul_apply]
  simp [left,Matrix.mul_apply,cols,rows]

theorem of_residual (a : Nonsingular A Q) (s : Disjoint Q S)
    (m : ∀ i ∈ S, ∀ j ∈ S, B i j = residual A Q i j) :
    Eliminated A Q B S := by
  refine ⟨s,a,?_⟩
  intro y u
  obtain ⟨x,hx,k,e⟩ := (canonical a s).lift y u
  refine ⟨x,hx,k,?_⟩
  intro i hi
  rw [e i hi,u.mul (residual A Q),u.mul B]
  apply sum_congr rfl
  intro j _
  exact congrArg (· * cut S y j) (m i hi j.val j.property).symm

end NR15.Root.Schur
