import NR15.Tier.StudyRated
/-! The monetary refinement may be inserted after pure lexicographic
selection, since distinct charges occupy disjoint coordinates. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Study
open NR15.Flag.Ordered Finset Module Submodule
open scoped Classical
variable {D I J F : Type} [Field F] [Fintype D] [DecidableEq D] [Finite I]
    {k : D → ℕ} {raw : Finset D → J → F} {v : I → J → F} {l : I → Finset D} {r : I → ℕ}

theorem layers {a : J → ℤ} {c : Finset D → ℤ} {s t : Finset D → ℤ}
    (h : ∀ A B, c A = c B → t A < t B → s A < s B) :
    greedy F (equalPart a c raw) s ⊆ greedy F (equalPart a c raw) t := by
  intro B g m
  apply g
  have d : (before F (equalPart a c raw) t B).map (layer F a (c B)) ≤
      before F (equalPart a c raw) s B := by
    rw [before_map]
    apply before_le
    intro A y
    rw [Function.comp_apply]
    by_cases e : c A = c B
    · have q : layer F a (c B) (equalPart a c raw A) = equalPart a c raw A := by
        funext i
        by_cases z : a i = c B <;> simp [layer,equalPart,e,z]
      rw [q]
      exact mem_before F (equalPart a c raw) (h A B e y)
    have q : layer F a (c B) (equalPart a c raw A) = 0 := by
      funext i
      by_cases z : a i = c A <;> simp [layer,equalPart,z,e]
    rw [q]
    exact zero_mem _
  have u : layer F a (c B) (equalPart a c raw B) = equalPart a c raw B := by
    funext i
    by_cases z : a i = c B <;> simp [layer,equalPart,z]
  rw [← u]
  exact d (mem_map_of_mem m)

theorem weighted_lex {a : J → ℤ} {w : D → ℤ} {y : Finset D → J → F}
    (b : Function.Injective k)
    (p : LinearIndependent F v)
    (c : Catalog F (graph raw) v l r)
    (d : Rated F (graph raw) v l r k)
    (g : raw = equalPart a (fun B => ∑ i ∈ B, w i) y) :
    Set.range l = greedy F raw (Radix.key k w) := by
  let s := Radix.key k 0
  have z (A B : Finset D) : s B < s A ↔ Higher k A B := by
    simp [s,Radix.earlier b]
  rw [lexicographic b c p d z,g]
  have h (A B : Finset D) (m : (∑ i ∈ A, w i) = (∑ i ∈ B, w i)) :
      s A < s B ↔ Radix.key k w A < Radix.key k w B := by
    simp [z B A,Radix.earlier b,m]
  exact Set.Subset.antisymm (layers (fun _ _ e => (h _ _ e).mpr))
    (layers (fun _ _ e => (h _ _ e).mp))

end NR15.Tier.Study
