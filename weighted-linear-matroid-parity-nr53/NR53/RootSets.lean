import NR53.Growing
import NR53.RootQuery
import NR53.LeafFees

/-! Read a root support with any prescribed set of unit axes.
The unit word is kept separate from the factors that may merge. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Wedge
open Matrix Finset Module Skew Skew.Hubs
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I]
  {D : Family F I U} {R : Hubs D H} {p s : I → ℤ}
  {B E : Form F (I → F)} {P : H → FamilyOut F I} {S : Set H}
  {Z : Finset I} {w b : ℤ} {x y : Ext F (I → F)}

def fixedAxes (F : Type) [Field F] (Z : Finset I) :=
  word F (axis F) Z.toList

omit [Fintype I] in
theorem fixed_grade (p s : I → ℤ) (Z : Finset I) :
    Exposure p s (∑ i ∈ Z, p i) (∑ i ∈ Z, s i) (fixedAxes F Z) (fixedAxes F Z) := by
  have u (l : List I) (n : l.Nodup) :
      Exposure p s (∑ i ∈ l.toFinset, p i) (∑ i ∈ l.toFinset, s i)
        (word F (axis F) l) (word F (axis F) l) := by
    induction l with
    | nil => rw [word,List.toFinset_nil,sum_empty,sum_empty]; exact .nil
    | cons i l ih =>
      obtain ⟨a,e⟩ := List.nodup_cons.mp n
      have h : i ∉ l.toFinset := by simpa using a
      rw [word,List.toFinset_cons,sum_insert h,sum_insert h]
      exact (ih e).left i
  simpa only [fixedAxes,toList_toFinset] using u Z.toList (nodup_toList _)

def payable (P : H → FamilyOut F I) (S : Set H) (B : Form F (I → F))
    (Z : Finset I) (w : ℤ) :=
  ∃ x, Raw (Join P S) w x ∧ vac (B.C (fixedAxes F Z * x)) ≠ 0

def testAxes (B : Form F (I → F)) (Z : Finset I) : Ext F (I → F) →ₗ[F] F :=
  vac.toLinearMap.comp (B.C.comp (LinearMap.mulLeft F (fixedAxes F Z)))

theorem zero_grade (r : Shape R p s P) (a : Compatible p s B E) :
    payable P S B Z (-(∑ i ∈ Z, p i)) ↔
    ∃ x, Mix (virtuals R) S x ∧ testAxes E Z x ≠ 0 := by
  have f : Submodule.span F (tightSet (Join P S)) = blends F (virtuals R) S := by
    rw [join_span]
    exact swap_parts (fun k _ => (r.real k).span)
  refine Iff.trans ?_ (span_detect f (testAxes E Z))
  have e {v d z t} (q : Join P S v d z t) :
      testAxes E Z t = if (∑ i ∈ Z, p i) + v = 0 then vac (B.C (fixedAxes F Z * z)) else 0 :=
    (((fixed_grade p s Z).product (q.bound (fun k _ => r.real k)).1).contract a).scalar.2
  constructor
  · rintro ⟨z,⟨d,t,q⟩,m⟩
    exact ⟨t,⟨_,_,_,q⟩,by rw [e q,add_neg_cancel,ite_eq_left rfl]; exact m⟩
  · rintro ⟨t,⟨v,d,z,q⟩,m⟩
    rw [e q] at m
    split at m
    next h =>
      have : v = -(∑ i ∈ Z, p i) := by omega
      subst v
      exact ⟨z,⟨_,_,q⟩,m⟩
    · exact (m rfl).elim

end NR53.Wedge
