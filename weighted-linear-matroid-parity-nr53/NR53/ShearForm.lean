import NR53.Peel

/-! Nonnegative contacts and their tight restrictions commute
with a simultaneous collection of admissible shears. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Wedge
open Matrix Finset Module Skew
variable {F I H G : Type} [Field F] [Fintype I] [DecidableEq I]
  {a : I → G} {A B : Form F (I → F)} {c d z : I → F}
  {x y : Ext F (I → F)}
variable {U V : Type} {D : Family F I U} {R : Hubs D H}
  {C : Family F I V} {S : Hubs C G} {f : H → G}
variable {p s : I → ℤ} {u r : ℤ} {k : I → I} {b : I → F}
  {L M : (I → F) →ₗ[F] (I → F)}

omit [Fintype I] in
theorem Compatible.pull (q : Compatible p s A B)
    (h : ∀ i, Exposure p s (p i) (s i) (gen F (L (axis F i))) (gen F (M (axis F i)))) :
    Compatible p s (A.pull L) (B.pull M) := by
  have e (i j) := (((h i).product (h j)).contract q).scalar
  simp only [Form.two,map_add,map_mul,vac_gen,zero_mul,zero_add,AlgHom.commutes,
    Algebra.algebraMap_self_apply] at e
  exact fun i => ⟨fun j => (e i j).1,fun j => (e i j).2⟩

omit [Fintype I] in
theorem Compatible.plus {C D : Form F (I → F)} (q : Compatible p s A B)
    (w : Compatible p s C D) : Compatible p s (A.plus C) (B.plus D) := by
  intro i
  constructor
  · intro j e
    change A.val _ _ + C.val _ _ ≠ 0 at e
    by_cases m : A.val (axis F i) (axis F j) = 0
    · exact (w i).lower _ (by rwa [m,zero_add] at e)
    exact (q i).lower _ m
  · intro j
    simp only [Form.plus,LinearMap.add_apply,(q i).tight,(w i).tight,ite_add_ite,add_zero]

def offsetMap (k : I → I) (b : I → F) : (I → F) →ₗ[F] (I → F) :=
  Matrix.toLin' (Matrix.of fun i j => (axis F j + b j • axis F (k j)) i)

theorem offset_axis (k : I → I) (b : I → F) (i : I) :
    offsetMap k b (axis F i) = axis F i + b i • axis F (k i) := by
  ext j
  rw [offsetMap,Matrix.toLin'_apply]
  exact dot_axis _ _

def supportAt (p : I → ℤ) (k : I → I) (b : I → F) (i : I) :=
  if p (k i) = p i then b i else 0

theorem Shear.priced (q : Shear p s k b L) (i : I) :
    Exposure p s (p i) (s i) (gen F (L (axis F i)))
      (gen F (offsetMap k (supportAt p k b) (axis F i))) :=
  q.expose (offset_axis _ _) i

theorem Shear.row (q : Shear p s k b L) {z c : I → F}
    (a : Priced p s u r (dotProductEquiv F I z) (dotProductEquiv F I c)) (i : I) :
    (z ⬝ᵥ L (axis F i) ≠ 0 → 0 ≤ u + p i ∧ r + s i = 0) ∧
    c ⬝ᵥ offsetMap k (supportAt p k b) (axis F i) =
      if u + p i = 0 then z ⬝ᵥ L (axis F i) else 0 := by
  have e := ((q.priced i).cut_pair a).scalar
  simp only [CliffordAlgebra.contractLeft_ι,AlgHom.commutes,
    Algebra.algebraMap_self_apply,dotProductEquiv_apply_apply] at e
  simpa only [add_comm u,add_comm r] using e

end NR53.Wedge
