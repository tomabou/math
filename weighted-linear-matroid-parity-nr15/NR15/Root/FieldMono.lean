import NR15.Root.FieldReach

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

variable {D E : Finset T} {b : Section T F} {c : Section I F}
    {L : List (Section T F)} {n : ℕ}
variable {χ : I → Bool} {d u : Bool}
open Hubs

theorem mono_slice (p : MonoRow χ d x) (u : Bool) :
    Skew.slice χ u x = if d = u then x else 0 := by
  ext i
  by_cases e : x i = 0
  · simp only [Skew.slice,e,ite_self]
    split <;> simp [e]
  rw [Skew.slice,p i e]
  split <;> rfl

theorem mono_orth (p : MonoRow χ d x) (q : MonoRow χ u y) (z : d ≠ u) :
    x ⬝ᵥ y = 0 := by
  rw [← show Skew.slice χ d x = x from (mono_slice p _).trans (ite_eq_left rfl),
    Skew.slice_dot,mono_slice q,ite_eq_right z.symm,dotProduct_zero]

theorem ray_mono (a : Graded K χ Bool.not) (q : MonoRow χ u f) (r : Ray K S f x) :
    ∃ d, MonoRow χ d x := by
  obtain ⟨i,t⟩ := Function.ne_iff.mp r.ne
  change x i ≠ 0 at t
  let y := Skew.slice χ (χ i) x
  have m : Rad K S y := by
    refine ⟨fun j w => by simp [y,Skew.slice,r.rad.1 _ w],?_⟩
    intro j w
    change K j ⬝ᵥ Skew.slice χ (χ i) x = 0
    have v : MonoRow χ (!(χ j)) (K j) := a j
    rw [← Skew.slice_dot,mono_slice v]
    split
    · exact r.rad.2 j w
    rw [zero_dotProduct]
  have o : f ⬝ᵥ y = 0 := by
    rw [show y = Skew.slice χ (χ i) x from rfl,← Skew.slice_dot,mono_slice q]
    split
    · exact r.orth
    rw [zero_dotProduct]
  obtain ⟨b,w⟩ := r.gen _ m o
  have e : b ≠ 0 := by
    intro z
    rw [z,zero_smul] at w
    have t₀ := congrFun w i
    exact t (by simpa [y,Skew.slice] using t₀)
  refine ⟨χ i,fun j n => ?_⟩
  by_contra c
  have v := congrFun w j
  exact mul_ne_zero e n (by simpa [y,Skew.slice,c,eq_comm] using v)

theorem mono_mul (a : Graded K χ Bool.not) (q : MonoRow χ u x) :
    MonoRow χ (!u) (K *ᵥ x) := by
  intro j p
  by_contra n
  have y : (!(χ j)) ≠ u := by
    intro e
    rw [← e,Bool.not_not] at n
    exact n rfl
  exact p (mono_orth (show MonoRow χ (!(χ j)) (K j) from a j) q y)

theorem grade_mask (a : Graded K χ Bool.not) : Graded (mask K h) χ Bool.not := by
  intro i j p
  exact a _ _ fun v => p (by simp [mask,v])

end NR15.Root.Fieldwork
