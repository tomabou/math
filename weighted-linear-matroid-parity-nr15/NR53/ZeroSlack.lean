import NR53.BranchSpan

/-! Factorization for disjoint parts before their first joint
contraction. Supports refer to the original axes at that stage. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Wedge
open Matrix Finset Module Skew

section
variable {F I J : Type} [Field F] [DecidableEq I] [DecidableEq J]
  {p s : I → ℤ} {w b u d : ℤ} {x y z t : Ext F (I → F)}

section

inductive OnAxes (S : Set I) : Ext F (I → F) → Prop
  | unit : OnAxes S 1
  | zero : OnAxes S 0
  | add {x y : Ext F (I → F)} : OnAxes S x → OnAxes S y → OnAxes S (x+y)
  | scale {x : Ext F (I → F)} (a : F) : OnAxes S x → OnAxes S (a • x)
  | left {x : Ext F (I → F)} {i : I} : i ∈ S → OnAxes S x → OnAxes S (basisElt F i * x)

namespace OnAxes
variable {S T : Set I} {i : I} {A B : Form F (I → F)}

theorem sub (a : OnAxes S x) (b : OnAxes S y) : OnAxes S (x-y) := by
  simpa [sub_eq_add_neg] using a.add (b.scale (-1))

theorem remove (a : OnAxes S x) (d : Dual F (I → F)) : OnAxes S (cut d x) := by
  induction a with
  | unit => rw [cut_one]; exact .zero
  | zero => rw [map_zero]; exact .zero
  | add _ _ h k => rw [map_add]; exact h.add k
  | scale r _ h => rw [map_smul]; exact h.scale r
  | left e g h => rw [basisElt,cut_gen]; exact (g.scale _).sub (h.left e)

theorem contract (a : OnAxes S x) (A : Form F (I → F)) : OnAxes S (A.C x) := by
  induction a with
  | unit => rw [A.one]; exact .unit
  | zero => rw [map_zero]; exact .zero
  | add _ _ h k => rw [map_add]; exact h.add k
  | scale r _ h => rw [map_smul]; exact h.scale r
  | left e _ h => rw [basisElt,A.expand]; exact (h.left e).add (h.remove _)

theorem cut_eq (a : OnAxes S x) {f g : Dual F (I → F)}
    (u : ∀ i ∈ S, f (axis F i) = g (axis F i)) : cut f x = cut g x := by
  induction a with
  | unit => rw [cut_one,cut_one]
  | zero => rw [map_zero,map_zero]
  | add _ _ h k => rw [map_add,map_add,h,k]
  | scale r _ h => rw [map_smul,map_smul,h]
  | left e _ h => rw [basisElt,cut_gen,cut_gen,u _ e,h]

theorem form_eq (a : OnAxes S x)
    (u : ∀ i ∈ S, ∀ j ∈ S, A.val (axis F i) (axis F j) = B.val (axis F i) (axis F j)) :
    A.C x = B.C x := by
  induction a with
  | unit => rw [A.one,B.one]
  | zero => rw [map_zero,map_zero]
  | add _ _ h k => rw [map_add,map_add,h,k]
  | scale r _ h => rw [map_smul,map_smul,h]
  | left e v h => rw [basisElt,A.expand,B.expand,h,(v.contract B).cut_eq (u _ e)]

theorem cut_product (a : OnAxes S x) {f : Dual F (I → F)} (h : cut f y = 0) :
    cut f (x*y) = cut f x * y := by
  induction a with
  | unit => rw [one_mul,h,cut_one,zero_mul]
  | zero => rw [zero_mul,map_zero,zero_mul]
  | add _ _ l r => rw [add_mul,map_add,l,r,map_add,add_mul]
  | scale r _ g => rw [smul_mul_assoc,map_smul,g,map_smul,smul_mul_assoc]
  | left _ _ g =>
    rw [mul_assoc,basisElt,cut_gen,cut_gen,g,sub_mul,smul_mul_assoc,mul_assoc]

theorem factor (a : OnAxes S x) (b : OnAxes T y)
    (e : ∀ i ∈ S, ∀ j ∈ T, A.val (axis F i) (axis F j) = 0) :
    A.C (x*y) = A.C x * A.C y := by
  induction a with
  | unit => rw [one_mul,A.one,one_mul]
  | zero => rw [zero_mul,map_zero,zero_mul]
  | add _ _ l r => rw [add_mul,map_add,l,r,map_add,add_mul]
  | scale r _ g => rw [smul_mul_assoc,map_smul,g,map_smul,smul_mul_assoc]
  | @left x i h u g =>
    have q : cut (A.val (axis F i)) (A.C y) = 0 := by
      rw [(b.contract A).cut_eq (g := 0) (fun j v => e i h j v),map_zero,LinearMap.zero_apply]
    rw [mul_assoc,basisElt,A.expand,A.expand,g,(u.contract A).cut_product q,add_mul,mul_assoc]

end OnAxes

end

/-! P.7. On a positive branch an admissible internal correction
can change the scalar but cannot change the two-axis term. -/
def packet (j : I) (c : F) (v : I → F) : Ext F (I → F) :=
  c • 1 + basisElt F j * gen F v

theorem on_pair_C (A : Form F (I → F)) (i j : I) :
    A.C (basisElt F i * basisElt F j) =
      basisElt F i * basisElt F j + A.val (axis F i) (axis F j) • 1 := by
  rw [basisElt,basisElt,A.two,Algebra.algebraMap_eq_smul_one]

theorem stars_C (A : Form F (I → F)) (j : I) (S : Set I) :
    Submodule.map A.C (Submodule.span F (stars F j S)) = Submodule.span F (stars F j S) := by
  let X := Submodule.span F (stars F j S)
  have a : (1 : Ext F (I → F)) ∈ X := Submodule.subset_span (Or.inl rfl)
  have m : (1 : Ext F (I → F)) ∈ X.map A.C := ⟨1,a,A.one⟩
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · rw [Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨v,e,rfl⟩
    have g : v ∈ X := Submodule.subset_span e
    rcases e with rfl|⟨i,_,_,rfl⟩
    · rw [A.one]; exact a
    rw [on_pair_C]
    exact X.add_mem g (X.smul_mem _ a)
  · intro v e
    have g : A.C v ∈ X.map A.C := ⟨v,Submodule.subset_span e,rfl⟩
    rcases e with rfl|⟨i,_,_,rfl⟩
    · exact m
    rw [on_pair_C] at g
    exact ((X.map A.C).add_mem_iff_left ((X.map A.C).smul_mem _ m)).mp g

theorem correct_span (A : Form F (I → F)) (j : I) (S : Set I) (V : Set (Ext F (I → F)))
    (a : Submodule.span F V = Submodule.span F (stars F j S)) :
    Submodule.span F (A.C '' V) = Submodule.span F (stars F j S) := by
  rw [← Submodule.map_span,a,stars_C]

end

/-! Construction of the zero-slack contact matrix. Alternation
on the diagonal is checked separately, also in characteristic 2. -/
section
variable {F I J U H : Type} [Field F] [Fintype I] [DecidableEq I]
  {D : Family F I U} {R : Hubs D H} {A : Matrix I I F}
variable {p s : I → ℤ} {B : Form F (I → F)}

omit [Fintype I] in
theorem square_cancel (M : I → I → F) (e : ∀ i, M i i = 0)
    (a : ∀ i j, M i j = - M j i) (S : Finset I) :
    ∑ i ∈ S, ∑ j ∈ S, M i j = 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S u h =>
    rw [sum_insert u,sum_insert u,e,zero_add]
    simp only [sum_insert u,sum_add_distrib,h,add_zero]
    apply eq_neg_iff_add_eq_zero.mp
    rw [← sum_neg_distrib]
    exact sum_congr rfl (fun j _ => a i j)

theorem alt_of_entries (e : ∀ i, A i i = 0) (a : ∀ i j, A i j = - A j i) : Alt A := by
  intro x
  simp only [dotProduct,mulVec,Finset.mul_sum]
  apply square_cancel
  · intro i; rw [e,zero_mul,mul_zero]
  · intro i j; rw [a i j]; ring

def tightMatrix (p : I → ℤ) (B : Form F (I → F)) : Matrix I I F :=
  Matrix.of fun i j => if p i + p j = 0 then B.val (axis F i) (axis F j) else 0

theorem tight_alt (p : I → ℤ) (B : Form F (I → F)) : Alt (tightMatrix p B) := by
  apply alt_of_entries
  · intro i; simp [tightMatrix,B.alt]
  · intro i j
    simp only [tightMatrix,of_apply,add_comm (p i) (p j)]
    split
    · exact B.skew _ _
    · exact (neg_zero).symm

def Legal (p s : I → ℤ) (B : Form F (I → F)) :=
  ∀ i j, B.val (axis F i) (axis F j) ≠ 0 → 0 ≤ p i + p j ∧ s i + s j = 0

theorem matrix_at (h : Alt A) (i j : I) :
    (matrixForm h).val (axis F i) (axis F j) = A i j := by
  change axis F i ⬝ᵥ A *ᵥ axis F j = _
  rw [axis_dot]; exact dot_axis _ _

theorem Legal.zero_slack (h : Legal p s B) :
    Compatible p s B (matrixForm (tight_alt p B)) := by
  intro i
  refine ⟨h i,fun j => ?_⟩
  rw [matrix_at]; rfl

theorem Compatible.grade {h : Alt A} (e : Compatible p s B (matrixForm h)) :
    Graded A (fun i => (p i,s i)) Neg.neg := by
  intro i j q
  have y := (e i).tight j
  rw [matrix_at] at y
  split at y
  next u =>
    have z := ((e i).lower j (y ▸ q)).2
    exact Prod.ext (by dsimp; omega) (by dsimp; omega)
  · exact (q y).elim

end

end NR53.Wedge
