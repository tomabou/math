import NR15.Root.HollowLarger

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Fieldwork
open NR53 NR15.Run Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {K B : Matrix I I F} {S T U Q R X Y Z : Finset I}
    {h k : I → I} {ρ : I → ℕ} {i j l : I}
    {x y f g : I → F}

/-- An active collection of stars in a larger physical universe. -/
structure Yard (K : Matrix I I F) (h : I → I) (S : Finset I) : Prop where
  form : Alt K
  idem : ∀ i, h (h i) = h i
  all : AllOrNone h S
  arms : ∀ i ∈ S, ∃ j, h j = h i ∧ j ≠ h i
  fresh : ∀ X, Live h S X → ¬ Nonsingular K X

theorem Yard.sub (a : Yard K h S) (p : T ⊆ S) (q : AllOrNone h T) :
    Yard K h T :=
  ⟨a.form,a.idem,q,fun _ m => a.arms _ (p m),fun _ l => a.fresh _ ⟨l.1.trans p,l.2⟩⟩

theorem Yard.flat (a : Yard K h S) (m : Live h S X) : Flat K X :=
  flat_of_even a.form (a.fresh _ m) (even_choice a.idem m.2.1)

theorem Yard.hub (a : Yard K h S) (m : i ∈ S) : h i ∈ S :=
  a.all _ m _ (a.idem i)

theorem pair_regular (a : Alt K) (n : K i j ≠ 0) : Nonsingular K {i,j} := by
  intro x t d
  have z : x j = 0 := by
    have e := d i (mem_insert_self ..)
    change (∑ k, K i k * x k) = 0 at e
    rw [sum_eq_single_of_mem j (mem_univ _)] at e
    · exact (mul_eq_zero.mp e).resolve_left n
    intro k _ m
    by_cases p : k = i
    · rw [p,a.diagonal,zero_mul]
    rw [t _ (by simp [p,m]),mul_zero]
  have b : x = Pi.single i (x i) := by
    ext k
    by_cases p : k = i
    · simp [p]
    rw [Pi.single_eq_of_ne p]
    by_cases m : k = j
    · rwa [m]
    exact t _ (by simp [p,m])
  have e := d j (by simp)
  rw [b,mulVec_single,Pi.smul_apply,Matrix.col_apply,a.entry] at e
  change -K i j * x i = 0 at e
  rw [b,(mul_eq_zero.mp e).resolve_left (neg_ne_zero.mpr n),Pi.single_zero]

theorem Yard.pin (a : Yard K h S) (m : i ∈ S) : K (h i) i = 0 := by
  by_cases b : i = h i
  · rw [← b,a.form.diagonal]
  by_contra n
  exact a.fresh _ ⟨insert_subset (a.hub m) (singleton_subset_iff.mpr m),
    Path.one_choice (a.idem i) rfl b,⟨_,mem_insert_self ..⟩⟩ (pair_regular a.form n)

end NR15.Root.Fieldwork
