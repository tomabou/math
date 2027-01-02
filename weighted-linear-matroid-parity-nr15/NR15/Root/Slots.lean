import NR15.Tier.Threshold
import NR15.Root.Capped

/-! Multilinear extraction at the root. The two admissible kinds of
priorities may coexist, and labels tied for weight are not strict moves. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Slots
open Finset Submodule
variable {F J M : Type} [Field F] [AddCommGroup M] [Module F M] [Fintype J] [DecidableEq J]
  {Y : J → Type} {T : (J → M) → F} {x : J → M}
  {a b : ∀ i, Y i} {u : ∀ i, Y i → M} {s : ∀ i, Set (Y i)}

def Separate (F : Type) [Field F] [Module F M] (T : (J → M) → F) :=
  ∀ (x : J → M) (i : J), ∃ f : M →ₗ[F] F, ∀ y, f y = T (Function.update x i y)

def Allowed (u : ∀ i, Y i → M) (s : ∀ i, Set (Y i)) (x : J → M) :=
  ∀ i, x i ∈ span F (u i '' s i)

def evaluate (u : ∀ i, Y i → M) (a : ∀ i, Y i) : J → M := fun i => u i (a i)

theorem one (h : Separate F T) (a : Allowed (F := F) u s x) (v : T x ≠ 0) (i : J) :
    ∃ y ∈ s i, T (Function.update x i (u i y)) ≠ 0 := by
  obtain ⟨f,hf⟩ := h x i
  by_contra! e
  have le : span F (u i '' s i) ≤ LinearMap.ker f := by
    apply span_le.mpr
    rintro _ ⟨y,hy,rfl⟩
    exact LinearMap.mem_ker.mpr ((hf _).trans (e y hy))
  have z := LinearMap.mem_ker.mp (le (a i))
  rw [hf,Function.update_eq_self] at z
  exact v z

theorem allowed_update {i : J} {z : M} (h : Allowed (F := F) u s x)
    (c : z ∈ span F (u i '' s i)) : Allowed (F := F) u s (Function.update x i z) := by
  intro j
  by_cases a : j = i
  · subst j; rw [Function.update_self]; exact c
  rw [Function.update_of_ne a]
  exact h j

theorem lift (h : Separate F T) (seed : ∀ i, Y i) (a : Allowed (F := F) u s x)
    (v : T x ≠ 0) : ∃ b, (∀ i, b i ∈ s i) ∧ T (evaluate u b) ≠ 0 := by
  have aux (D : Finset J) : ∃ (b : ∀ i, Y i) (z : J → M), Allowed (F := F) u s z ∧
      T z ≠ 0 ∧ ∀ i ∈ D, b i ∈ s i ∧ z i = u i (b i) := by
    induction D using Finset.induction_on with
    | empty => exact ⟨seed,x,a,v,by simp⟩
    | @insert i D hi ih =>
      obtain ⟨b,z,g,p,m⟩ := ih
      obtain ⟨y,hy,t⟩ := one h g p i
      refine ⟨Function.update b i y,Function.update z i (u i y),
        allowed_update g (subset_span ⟨y,hy,rfl⟩),t,?_⟩
      intro j hj
      rcases mem_insert.mp hj with rfl|l
      · simpa only [Function.update_self,and_true] using hy
      have n : j ≠ i := fun e => hi (e ▸ l)
      simpa only [Function.update_of_ne n] using m j l
  obtain ⟨b,z,_,p,m⟩ := aux univ
  have eq : evaluate u b = z := funext (fun i => (m i (mem_univ _)).2.symm)
  exact ⟨b,fun i => (m i (mem_univ _)).1,eq.symm ▸ p⟩

end NR15.Root.Slots
