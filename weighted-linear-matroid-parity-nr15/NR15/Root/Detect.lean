import NR15.Root.Divide
import NR53.PreferredScan

/-! Boolean test for a nonzero response contact from one
component into another, in the actual NR53 rectangular scan. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Path
open NR53 NR53.Skew NR53.Skew.Hubs Matrix Finset NR53.Front Classical
variable {F I H U : Type} [Field F] [Fintype I] [DecidableEq I] [Fintype U]
  {D : Family F I U} {R : Hubs D H} {E : R.Resolution} {g : Guide E}
  {k l : H} {i j : I}

theorem marker : g.point i = g.pin k ↔ E.together k (R.ofAxis i) := by
  rw [eq_comm]
  exact g.group

theorem in_space (r : g.active i) (p : g.point i = g.pin k) :
    space E k (g.vec i) := by
  have t := marker.mp p
  by_cases h : E.full k
  · rw [space,ite_eq_left h]
    have u := (E.span _).mp (g.member r)
    exact ⟨fun j e => g.on_block i _ (fun q => e (mem_scope.mpr (E.eqv.trans t q))),u.1 _ h⟩
  have z := E.singleton t h
  subst k
  rw [space,ite_eq_right h,g.trivial_vec h]
  rw [Guide.active,ite_eq_right h] at r
  rw [congrArg (axis F) r.2]
  exact lone_axis _

theorem colored_contact {γ : I → Bool} {b : Bool}
    (a : Graded D.B γ Bool.not) (v : MonoRow γ b D.c)
    (t : D.B j ⬝ᵥ g.vec i ≠ 0) : γ i = ! γ j :=
  (g.parallel a (fun q => Bool.not_not _) v i).cross (a j) (by rwa [dotProduct_comm])

theorem vanish (r : ¬E.dark k) (j : I)
    (h : ∀ i, g.point i = g.pin k → g.active i → D.B j ⬝ᵥ g.vec i = 0)
    (x : I → F) (m : space E k x) : D.B j ⬝ᵥ x = 0 := by
  by_cases q : E.full k
  · have v := g.atPin q
    have b (i) (u : E.together k (R.ofAxis i)) :
        D.B j i = (D.B j (g.pin k) / E.row k (g.pin k)) * E.row k i := by
      by_cases e : i = g.pin k
      · rw [e,div_mul_cancel₀ _ v]
      have z := (marker (g:=g)).mpr u
      have f := (E.same u).mp q
      have d : i ≠ g.point i := fun p => e (p.trans z)
      have t := h i z (by rw [Guide.active,ite_eq_left f]; exact d)
      rw [Guide.vec,dotProduct_sub,dotProduct_smul,dot_axis,dot_axis,
        Guide.coeff,ite_eq_left (And.intro f d),z,← E.agree u,smul_eq_mul,sub_eq_zero] at t
      rw [t]
      ring
    let c := D.B j (g.pin k) / E.row k (g.pin k)
    have y : D.B j ⬝ᵥ x = (c • E.row k) ⬝ᵥ x := by
      apply sum_congr rfl
      intro i _
      by_cases m' : E.together k (R.ofAxis i)
      · rw [b _ m']; rfl
      rw [outside m m',mul_zero,mul_zero]
    rw [space,ite_eq_left q] at m
    rw [y,smul_dotProduct,m.2,smul_zero]
  have z : g.point (R.hub k) = g.pin k := by rw [Guide.point,R.own]
  have t := h _ z (by rw [Guide.active,R.own,ite_eq_right q]; exact ⟨r,rfl⟩)
  rw [g.trivial_vec (by rw [R.own];exact q),dot_axis] at t
  rw [space,ite_eq_right q] at m
  apply sum_eq_zero
  intro i _
  by_cases e : i = R.hub k
  · rw [e,t,zero_mul]
  rw [m i e,mul_zero]

end NR15.Root.Path
