import NR53.ReleaseAxes
import NR53.NoFusion

/-! P.11.1. Expanding one temporary gate. Testing the original row
of its mate, on a support omitting the gate, gives the same scalar
up to a single sign independent of the support. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Wedge
open Matrix Finset Module Skew Skew.Hubs Classical
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I]
  {D : Family F I U} {R : Hubs D H} {p s : I → ℤ} {x y : Ext F (I → F)}
  {w b : ℤ} {j : I} {L : Set I}

variable {A : Matrix I I F} {c : I → F} {i : I}

theorem form_at (a : Alt A) (i : I) :
    (matrixForm a).val (axis F i) = dotProductEquiv F I (A i) := by
  apply LinearMap.ext
  intro v
  change axis F i ⬝ᵥ A *ᵥ v = A i ⬝ᵥ v
  rw [axis_dot]; rfl

omit [DecidableEq I] in
theorem triple {V : Type} [AddCommGroup V] [Module F V]
    (f g d : Dual F V) {u v : V} {x : Ext F V}
    (q : f u = 0) (e : g u = 0) (m : g v = 1) (n : d v = 0)
    (t : cut g x = 0) :
    vac (cut g (cut f (gen F u * (gen F v * x) + cut d (gen F v * x)))) =
      - vac (cut d (cut f x)) := by
  have b : cut g (cut d x) = 0 := by rw [cut_swap,t,map_zero,neg_zero]
  rw [map_add,map_add,map_add,cut_gen,q,zero_smul,zero_sub,map_neg,cut_gen,e,
    zero_smul,zero_sub,neg_neg,map_mul,vac_gen,zero_mul,zero_add,cut_gen,n,
    zero_smul,zero_sub,map_neg,map_neg,cut_gen,map_sub,map_smul,b,smul_zero,zero_sub,
    neg_neg,cut_gen,m,one_smul,map_sub,map_mul,vac_gen,zero_mul,sub_zero,cut_swap f d,map_neg]

theorem copy_identity (a : Alt A) (v : ∀ l, A j l = 0)
    (e : i ≠ j) (q : c i = 0) (t : OnAxes {l | l ≠ j} x) :
    tested (matrixForm a) c (axis F j) (basisElt F i * basisElt F j * x) =
      - tested (matrixForm a) c (A i) x := by
  let d := dotProductEquiv F I
  have b : (matrixForm a).val (axis F j) = 0 := by
    rw [form_at,show A j = 0 from funext v,map_zero]
  have u : cut (d (axis F j)) ((matrixForm a).C x) = 0 := by
    rw [(t.contract _).cut_eq (g := 0) (by
      intro l m
      change l ≠ j at m
      simp [d,axis,m,dotProductEquiv_apply_apply]),map_zero,LinearMap.zero_apply]
  rw [tested_eq,tested_eq,mul_assoc,basisElt,basisElt,Form.expand,Form.expand,
    b,map_zero,LinearMap.zero_apply,add_zero,form_at]
  refine triple _ _ _ ?_ ?_ ?_ ?_ u
  · rw [dotProductEquiv_apply_apply,dot_axis,q]
  · rw [dotProductEquiv_apply_apply,dot_axis]; simp [axis,e]
  · rw [dotProductEquiv_apply_apply,dot_axis]; simp [axis]
  · rw [dotProductEquiv_apply_apply,dot_axis,a.entry,v,neg_zero]

end NR53.Wedge
