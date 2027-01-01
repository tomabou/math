import FastLDMI.DTree.Rapid.Sites

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

open Arms.Dag MM Online Slots
namespace Rapid
variable {R : Type} [Fintype R] [DecidableEq R]
    {p : Online.Layout g T R} {d w : Finset I} {j : I} {l l₁ l₂ : List I}
    {g₀ : Kernels} {ε S T' C D U : ℝ} {m n k : ℕ}
    {c : Slots.Chart g T K R} {r r₁ r₂ : Replies g K}
    {post : Post g K} {fee : Fee g K} {ask : Children g K}
    {Z Z₁ Z₂ : LDMI.Mat (Slots T I R) K}

/-! # Delaying multiple exchanges until their responses are known

The congruence of a later installation acts outside every earlier
exchange. The full list can therefore be evaluated with all fresh rows
written first and just one block pivot at the end.
-/

def spray (p : Online.Layout g T R) (r : Replies g K) :
    List I → LDMI.Mat (Slots T I R) K → LDMI.Mat (Slots T I R) K
  | [],Z => Z
  | j::l,Z => spray p r l (mixed (fresh T R j) (coordinates T I (p.lookup j)) (r j).ray Z)

omit [DecidableEq V]

theorem spray_alt (p : Online.Layout g T R) (r : Replies g K) (l : List I) (a : Alt Z) :
    Alt (spray p r l Z) := by
  induction l generalizing Z with
  | nil => exact a
  | cons j l ih => exact ih (mixed_alt a _ _ _)

theorem spray_congr (p : Online.Layout g T R) (f : ∀ j ∈ l, r j = r₁ j) (Z : LDMI.Mat (Slots T I R) K) :
    spray p r l Z = spray p r₁ l Z := by
  induction l generalizing Z with
  | nil => rfl
  | cons j l ih =>
    rw [spray,spray,f j (by simp)]
    exact ih (fun i h => f i (List.mem_cons_of_mem j h)) _

theorem spray_append (p : Online.Layout g T R) (r : Replies g K) (l₁ l₂ : List I)
    (Z : LDMI.Mat (Slots T I R) K) :
    spray p r (l₁++l₂) Z = spray p r l₂ (spray p r l₁ Z) := by
  induction l₁ generalizing Z with
  | nil => rfl
  | cons j l ih => rw [List.cons_append,spray,spray,ih]

theorem spray_transport (p : Online.Layout g T R) (r : Replies g K)
    (q : Pivot Z (swaps T R l₁) Z₁) (u : l₁.Disjoint l₂) :
    Pivot (spray p r l₂ Z) (swaps T R l₁) (spray p r l₂ Z₁) := by
  induction l₂ generalizing Z Z₁ with
  | nil => exact q
  | cons j l ih =>
    have n : j ∉ l₁ := fun v => u v (by simp)
    have a : fresh T R j ∉ swaps T R l₁ := by
      intro y
      obtain ⟨i,m,k⟩ := mem_biUnion.mp y
      have v : j ≠ i := fun e => n (e.symm ▸ List.mem_toFinset.mp m)
      simp [twins,old,Slots.fresh,v] at k
    have b : ∀ x, coordinates T I (p.lookup j) x ∉ swaps T R l₁ := by
      intro x y
      obtain ⟨i,m,k⟩ := mem_biUnion.mp y
      simp [twins,old,Slots.fresh,coordinates,raw] at k
    exact ih (mixed_pivot q a b (r j).ray) (fun _ d h => u d (List.mem_cons_of_mem _ h))

theorem spray_pivot (u : l₁.Disjoint l₂) (w : ∀ j ∉ l₂, r₂ j = r₁ j)
    (x : Pivot (spray p r₁ l₁ Z) (swaps T R l₁) Z₁)
    (y : Pivot (spray p r₂ l₂ Z₁) (swaps T R l₂) Z₂) :
    Pivot (spray p r₂ (l₁++l₂) Z) (swaps T R (l₁++l₂)) Z₂ := by
  have v : ∀ j ∈ l₁, r₂ j = r₁ j := fun j h => w j (u h)
  rw [spray_append,spray_congr p v,swaps_append _ _ u]
  exact (spray_transport p r₂ x u).comp y

end Rapid

end
end FastLDMI.DTree
