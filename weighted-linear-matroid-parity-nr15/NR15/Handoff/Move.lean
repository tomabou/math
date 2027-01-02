import NR15.Journal.Apply
import NR15.Journal.Single
import NR53.WideLabTrailPrimer
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Handoff

open NR53 Matrix Finset NR53.Wedge NR53.Phys NR53.Front NR53.Repair
open NR15.Ridge NR15.Volume NR15.Journal
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n d t H N h J u l b k j₀ i₀ : ℕ}
 {i j a : Fin n} {S C U : Set (Fin n)} {g g' : Fin n → Fin n}
 {G K : Matrix (Fin n) (Fin n) F} {x y : Fin n → F} {γ : Fin n → Bool}
 {A B V W : Grid F} {p : Mouth.Scale} {z z' : Cabinet F} {f : Mem Bool} {r : Ids}
 {ι : Type*} {T : ι → ℝ} {δ : ℝ}


def Inside (S : Set (Fin n)) (g : Fin n → Fin n) :=
  ∀ i j, g i = g j → (i ∈ S ↔ j ∈ S)
def Stays (C : Set (Fin n)) (G : Matrix (Fin n) (Fin n) F) :=
  (∀ i ∉ C, ∀ j, G i j = (1 : Matrix (Fin n) (Fin n) F) i j) ∧
    (∀ i ∈ C, ∀ j, G i j ≠ 0 → j ∈ C)

namespace Stays
variable (q : Stays C G)
include q

theorem outside (w : i ∉ C) (x : Fin n → F) : (G *ᵥ x) i = x i := by
  rw [mulVec,dotProduct]
  simp [q.1 i w,one_apply]

theorem agree (w : i ∈ C) (e : ∀ j ∈ C, x j = y j) :
    (G *ᵥ x) i = (G *ᵥ y) i := by
  simp only [mulVec,dotProduct]
  refine sum_congr rfl fun j _ => ?_
  by_cases r : G i j = 0
  · rw [r,zero_mul,zero_mul]
  rw [e j (q.2 i w j r)]

theorem monotone (w : C ⊆ S) : Stays S G := by
  refine ⟨fun i t => q.1 i (fun v => t (w v)),?_⟩
  intro i t j e
  by_cases u : i ∈ C
  · exact w (q.2 _ u _ e)
  have : i = j := by
    by_contra h
    rw [q.1 i u,one_apply_ne h] at e
    exact e rfl
  rwa [← this]

theorem comp {D : Matrix (Fin n) (Fin n) F} (v : Stays C D) : Stays C (G * D) := by
  constructor
  · intro i w j
    simp [mul_apply,q.1 i w,one_apply,v.1 i w]
  intro i h j e
  by_contra l
  apply e
  rw [Matrix.mul_apply]
  refine sum_eq_zero fun a _ => ?_
  by_cases r : G i a = 0
  · rw [r,zero_mul]
  by_cases k : D a j = 0
  · rw [k,mul_zero]
  exact absurd (v.2 a (q.2 _ h _ r) j k) l

end Stays


end NR15.Handoff
