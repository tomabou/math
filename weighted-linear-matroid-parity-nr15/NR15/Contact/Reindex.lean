import NR15.Contact.Bound

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Contact

open NR53 NR53.Skew NR53.Wedge NR53.Wedge.Spin Matrix Finset NR15.Flag
variable {F : Type} [Field F] [DecidableEq F] {n m r w h k g : ℕ}
  {A C : Matrix (Fin n) (Fin n) F} {X : List (Fin n)} {s : Fin n → Bool}
  {Z : ℕ → Fin n → F} {π : Aux.Table F} {x : Flip.Request F} {i j : Fin n}
  {I : Type*} {δ : ℝ}
  {e : Fin m ↪ Fin n} {D : Matrix (Fin m) (Fin m) F} {c : Mem F} {d : Mem ℕ}
open NR53.Skew.Hubs
open scoped Classical

def restrict (F : Type) [Field F] (e : Fin m ↪ Fin n) :
    (Fin n → F) →ₗ[F] (Fin m → F) where
  toFun f := f ∘ e
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem restrict_axis (u : Fin m) :
    restrict F e (axis F (e u)) = axis F u := by
  ext i
  change axis F (e u) (e i) = _
  simp [axis,Pi.single_apply,e.injective.eq_iff]

structure Copy (C : Matrix (Fin n) (Fin n) F) (D : Matrix (Fin m) (Fin m) F)
    (e : Fin m ↪ Fin n) (c : Mem F) (d : Mem ℕ) (r : ℕ) (s : Fin n → Bool) : Prop where
  loc : ∀ i, d i.val = (e i).val
  color : ∀ i, s (e i) = true ↔ i.val < r
  entry : ∀ i j, D i j =
    if c i.val = 0 then if c j.val = 0 then C (e i) (e j) else 0 else 0

def Survive (e : Fin m ↪ Fin n) (c : Mem F) (v : Fin n → F) :=
  ∀ i, v i ≠ 0 → ∃ j : Fin m, e j = i ∧ c j.val = 0

namespace Survive
variable {v : Fin n → F}
variable (q : Survive e c v)
include q

theorem within (i : Fin n) (a : i ∉ Set.range e) : v i = 0 := by
  by_contra h
  obtain ⟨j,b,_⟩ := q i h
  exact a ⟨j,b⟩

theorem empty (i : Fin m) (a : c i.val ≠ 0) : v (e i) = 0 := by
  by_contra h
  obtain ⟨j,b,u⟩ := q _ h
  exact a ((e.injective b) ▸ u)

theorem left (p : Copy C D e c d r s) (i : Fin m) :
    ((restrict F e v) ᵥ* D) i = if c i.val = 0 then (v ᵥ* C) (e i) else 0 := by
  simp only [vecMul,dotProduct]
  change (∑ j, v (e j) * D j i) = _
  by_cases a : c i.val = 0
  · rw [ite_eq_left a]
    apply Fintype.sum_of_injective e e.injective
    · intro j u;rw [q.within _ u,zero_mul]
    intro j
    by_cases b : c j.val = 0
    · simp [p.entry,a,b]
    simp [q.empty j b]
  simp [p.entry,a]

theorem right (p : Copy C D e c d r s) (i : Fin m) :
    (D *ᵥ restrict F e v) i = if c i.val = 0 then (C *ᵥ v) (e i) else 0 := by
  simp only [mulVec,dotProduct]
  change (∑ j, D i j * v (e j)) = _
  by_cases a : c i.val = 0
  · rw [ite_eq_left a]
    apply Fintype.sum_of_injective e e.injective
    · intro j u;rw [q.within _ u,mul_zero]
    intro j
    by_cases b : c j.val = 0
    · simp [p.entry,a,b]
    simp [q.empty j b]
  simp [p.entry,a]

theorem pair {u : Fin n → F} (t : Survive e c u) (p : Copy C D e c d r s) :
    restrict F e v ⬝ᵥ D *ᵥ restrict F e u = v ⬝ᵥ C *ᵥ u := by
  change (∑ j, v (e j) * (D *ᵥ restrict F e u) j) = _
  unfold dotProduct
  apply Fintype.sum_of_injective e e.injective
  · intro j h;rw [q.within _ h,zero_mul]
  intro j
  by_cases b : c j.val = 0
  · simp [t.right p,b]
  simp [q.empty j b]

end Survive


end NR15.Contact
