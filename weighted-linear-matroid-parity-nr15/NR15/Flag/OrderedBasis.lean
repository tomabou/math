import NR15.Tier.Threshold
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Triangular replacement of an abstract priority basis. The priority
key is for proofs, it may contain more information than an integer
rank stored beside each displayed column. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered
open NR15.Tier Finset Submodule Module
open scoped Classical
variable {F J M V K I D : Type} [Field F] [LinearOrder K]
  [AddCommGroup M] [Module F M] [AddCommGroup V] [Module F V]
  {v : I → V} {key : I → K} {i : I} {x y z : V}
  {P W : Submodule F V}

def Leads (P : Submodule F V) (x y : V) : Prop :=
  ∃ t : F, t ≠ 0 ∧ x - t • y ∈ P

namespace Leads
variable (h : Leads P x y)
include h

theorem trans (k : Leads P y z) : Leads P x z := by
  obtain ⟨a,b,e⟩ := h
  obtain ⟨t,u,n⟩ := k
  refine ⟨a*t,mul_ne_zero b u,?_⟩
  have m := P.add_mem e (P.smul_mem a n)
  rwa [smul_sub,smul_smul,sub_add_sub_cancel] at m

theorem eq (a : P ≤ W) : x ∈ W ↔ y ∈ W := by
  obtain ⟨t,u,n⟩ := h
  constructor
  · intro l
    have m := W.sub_mem l (a n)
    rw [sub_sub_cancel] at m
    simpa only [inv_smul_smul₀ u] using W.smul_mem t⁻¹ m
  intro l
  simpa using W.add_mem (a n) (W.smul_mem t l)

theorem map (f : V →ₗ[F] M) : Leads (P.map f) (f x) (f y) := by
  obtain ⟨t,u,n⟩ := h
  exact ⟨t,u,_,n,by rw [map_sub,map_smul]⟩

end Leads

def Copy (F : Type) [Field F] [Module F V]
    (v : I → V) (key : I → K) (u : ↥(greedy F v key) → V) :=
  ∀ i, Leads (before F v key i.val) (v i.val) (u i)

namespace Copy
variable [Finite I] {u : ↥(greedy F v key) → V}
    (a : Copy F v key u)
include a

theorem complete (P : Submodule F V) {fits : I → Prop}
    (down : ∀ i j, key j < key i → fits i → fits j)
    (base : ∀ i : ↥(greedy F v key), fits i.val → u i ∈ P)
    (i : I) (h : fits i) : v i ∈ P := by
  let _ := Fintype.ofFinite I
  by_contra e
  let s := univ.filter (fun i => fits i ∧ v i ∉ P)
  obtain ⟨j,m,t⟩ := exists_min_image s key ⟨i,mem_filter.mpr ⟨mem_univ _,h,e⟩⟩
  obtain ⟨g,r⟩ := (mem_filter.mp m).2
  have l : before F v key j ≤ P := by
    apply before_le
    intro k q
    by_contra n
    exact (t k (mem_filter.mpr ⟨mem_univ _,down _ _ q g,n⟩)).not_gt q
  have b : j ∈ greedy F v key := fun q => r (l q)
  exact r (((a ⟨j,b⟩).eq l).mpr (base ⟨j,b⟩ g))

theorem same (i : I) : before F v key i =
    span F (u '' {j | key j.val < key i}) := by
  apply le_antisymm
  · apply before_le
    exact a.complete _ (fits:=fun j => key j < key i)
      (fun _ _ t l => t.trans l) (fun j h => subset_span ⟨_,h,rfl⟩)
  apply span_le.mpr
  rintro _ ⟨j,h,rfl⟩
  exact ((a j).eq (before_le (fun _ t => mem_before F v (t.trans h)))).mp
    (mem_before F v h)

end Copy
end NR15.Flag.Ordered
