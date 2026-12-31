import NR53.Tangent

/-! A part has a pivot and at least one other coordinate. Candidate
directions share the pivot literally. They need not be disjoint pairs. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Skew
open Matrix Finset
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I] [Fintype U]

def axis (F : Type) [Field F] (i : I) : I → F := Pi.single i (1:F)
@[simp] theorem dot_axis (x : I → F) (i : I) : x ⬝ᵥ axis F i = x i :=
  by rw [axis,dotProduct_single,mul_one]
@[simp] theorem axis_dot (x : I → F) (i : I) : axis F i ⬝ᵥ x = x i :=
  by rw [axis,single_dotProduct,one_mul]

structure Hubs (D : Family F I U) (H : Type) where
  ofAxis : I → H
  hub : H → I
  tip : U → I
  own : ∀ k, ofAxis (hub k) = k
  diff : ∀ i, tip i ≠ hub (ofAxis (tip i))
  cover : ∀ x, x = hub (ofAxis x) ∨ ∃ i, tip i = x
  exists_tip : ∀ k, ∃ i, ofAxis (tip i) = k
  direction : ∀ i, D.J i = biv (axis F (tip i)) (axis F (hub (ofAxis (tip i))))

namespace Hubs
variable {D : Family F I U} (R : Hubs D H) {t : U → F}

def tag (i : U) := R.ofAxis (R.tip i)
def Full (t : U → F) (k : H) := D.row t (R.hub k) ≠ 0
def Silent (t : U → F) (k : H) := ∀ x, R.ofAxis x = k → D.row t x = 0

omit [Fintype U] in
theorem act (i : U) (v : I → F) :
    D.J i *ᵥ v = v (R.hub (R.tag i)) • axis F (R.tip i) -
      v (R.tip i) • axis F (R.hub (R.tag i)) := by
  rw [R.direction,biv_action,axis_dot,axis_dot]; rfl

omit [Fintype U] in
theorem dot (i : U) (v z : I → F) :
    (D.J i *ᵥ v) ⬝ᵥ z =
      v (R.hub (R.tag i))*z (R.tip i) - v (R.tip i)*z (R.hub (R.tag i)) := by
  rw [R.act,sub_dotProduct,smul_dotProduct,smul_dotProduct,
    axis_dot,axis_dot,smul_eq_mul,smul_eq_mul]

omit [Fintype U] in
theorem on_tag {i : U} {x : I} (h : R.ofAxis x ≠ R.tag i) (v : I → F) :
    (D.J i *ᵥ v) x = 0 := by
  have p : x ≠ R.tip i := fun e => h (congrArg _ e)
  have q : x ≠ R.hub (R.tag i) := fun e => h ((congrArg _ e).trans (R.own _))
  simp [R.act,axis,p,q]

theorem no_edge (h : D.Generic t) [Infinite F] {i : U} (l : ¬R.Full t (R.tag i)) (j : U) :
    D.pair (D.formAt t) (D.row t) i j = 0 := by
  have b := not_ne_iff.mp l
  change (D.J i *ᵥ D.row t) ⬝ᵥ D.change t j = 0
  rw [R.dot,b,h.zero b,zero_mul,mul_zero,sub_zero]

theorem reverse (h : D.Generic t) (i j : U) :
    D.pair (D.formAt t) (D.row t) i j = -D.pair (D.formAt t) (D.row t) j i :=
  h.good.altP.skew _ _

theorem Full.proportion {R : Hubs D H} {k : H} (b : R.Full t k) (u : I → F)
    (z : ∀ i, R.tag i = k → (D.J i *ᵥ D.row t) ⬝ᵥ u = 0) :
    ∃ d : F, ∀ x, R.ofAxis x = k → u x = d * D.row t x := by
  refine ⟨u (R.hub k)/D.row t (R.hub k),fun x hx => ?_⟩
  unfold Full at b
  rcases R.cover x with e|⟨i,rfl⟩
  · rw [hx] at e
    rw [e,div_mul_cancel₀ _ b]
  · change R.tag i = k at hx
    have q := z i hx
    rw [R.dot,hx,sub_eq_zero] at q
    rw [div_mul_eq_mul_div,eq_div_iff b,mul_comm,q,mul_comm]

end Hubs
end NR53.Skew
