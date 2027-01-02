import NR15.Root.Det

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


structure Cross (K : Matrix I I F) (S T : Finset I) (c d : I → F) : Prop where
  form : Alt K
  apart : Disjoint S T
  entry : ∀ i ∈ T, ∀ j ∈ S, K i j = d i * c j

theorem on_split (p : On (S ∪ T) z) :
    ∃ x y, On S x ∧ On T y ∧ z = x+y := by
  let x := extend S (cut S z)
  refine ⟨x,z-x,extend_on _ _,?_,(add_sub_cancel ..).symm⟩
  intro i m
  by_cases u : i ∈ S
  · simp [x,extend,u,cut]
  simp [x,extend,u,p i (by simp [m,u])]

theorem dot_on (l : On S x) (q : ∀ i ∈ S, a i = b i) : x ⬝ᵥ a = x ⬝ᵥ b :=
  sum_congr rfl fun i _ => by
    by_cases m : i ∈ S
    · rw [q i m]
    rw [l _ m,zero_mul,zero_mul]

namespace Cross
variable (u : Cross K S T c d)
include u

theorem lr (m : i ∈ T) (v : On S x) : (K *ᵥ x) i = d i * (c ⬝ᵥ x) := by
  change K i ⬝ᵥ x = _
  rw [← smul_eq_mul,← smul_dotProduct,dotProduct_comm,dotProduct_comm _ x]
  exact dot_on v fun j g => u.entry _ m _ g

theorem rl (m : i ∈ S) (v : On T y) : (K *ᵥ y) i = -(c i * (d ⬝ᵥ y)) := by
  change K i ⬝ᵥ y = _
  rw [← neg_mul,← smul_eq_mul,← smul_dotProduct,dotProduct_comm,dotProduct_comm _ y]
  exact dot_on v fun j g => by
    rw [u.form.entry,u.entry _ g _ m,Pi.smul_apply,smul_eq_mul,neg_mul,mul_comm]

theorem left (v : Rad K S x) (w : c ⬝ᵥ x = 0) : Rad K (S ∪ T) x := by
  refine ⟨v.1.mono subset_union_left,?_⟩
  intro i m
  rcases mem_union.mp m with g|g
  · exact v.2 _ g
  rw [u.lr g v.1,w,mul_zero]

theorem right (v : Rad K T y) (w : d ⬝ᵥ y = 0) : Rad K (S ∪ T) y := by
  refine ⟨v.1.mono subset_union_right,?_⟩
  intro i m
  rcases mem_union.mp m with g|g
  · rw [u.rl g v.1,w,mul_zero,neg_zero]
  exact v.2 _ g

theorem dots (v : On S x) (w : On T y) : y ⬝ᵥ K *ᵥ x = (c ⬝ᵥ x) * (d ⬝ᵥ y) := by
  rw [dotProduct_comm d y,← smul_eq_mul,← dotProduct_smul]
  exact dot_on w fun i m => by rw [u.lr m v,Pi.smul_apply,smul_eq_mul,mul_comm]

theorem decompose (l : Flat K S) (m : Flat K T) (v : Ray K S c p) (w : Ray K T d q)
    (a : Rad K (S ∪ T) z) : ∃ r s : F, z = r • p + s • q := by
  obtain ⟨x,y,g,h,rfl⟩ := on_split a.1
  obtain ⟨i,b,t⟩ := v.witness l
  obtain ⟨j,f,k⟩ := w.witness m
  have c0 : c ⬝ᵥ x = 0 := by
    have e := a.dot (f.1.mono subset_union_right)
    rw [mulVec_add,dotProduct_add,f.ann u.form h,u.dots g f.1,add_zero] at e
    exact (mul_eq_zero.mp e).resolve_right k
  have d0 : d ⬝ᵥ y = 0 := by
    have e := a.dot (b.1.mono subset_union_left)
    rw [mulVec_add,dotProduct_add,b.ann u.form g,u.form.skew i y,u.dots b.1 h,
      zero_add,neg_eq_zero] at e
    exact (mul_eq_zero.mp e).resolve_left t
  obtain ⟨r,e⟩ := v.gen x ⟨g,fun j p => by
    have o := a.2 j (mem_union_left _ p)
    rwa [mulVec_add,Pi.add_apply,u.rl p h,d0,mul_zero,neg_zero,add_zero] at o⟩ c0
  obtain ⟨s,o⟩ := w.gen y ⟨h,fun j p => by
    have o := a.2 j (mem_union_right _ p)
    rwa [mulVec_add,Pi.add_apply,u.lr p g,c0,mul_zero,zero_add] at o⟩ d0
  exact ⟨r,s,by rw [e,o]⟩

end Cross

end NR15.Root.Flag
