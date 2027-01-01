import FastLDMI.DTree.Names

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

/-! # Choosing the best of two supersets of the light alternatives -/

open Arms.Dag MM Blocking.Emit
namespace Match
variable {P Q : Type} [Fintype P] [Fintype Q] [DecidableEq P] [DecidableEq Q]
    {p : Finset T} {q : Finset V} {t : Finset T} {s : Finset V}
    {α : P → T} {β : Q → V} {A : LDMI.Mat (Axes T V) K}
variable {h l q₁ q₂ : Finset V} {x y : Option (Win T V)}


def Exclusive (A : LDMI.Mat (Axes T V) K) (h : Finset V) :=
  ∀ t s, Reg A (axes t s) → ∀ i ∈ h, i ∈ s → ∀ j ∈ h, j ∈ s → i = j

omit [DecidableEq T] [DecidableEq V] in
theorem Exclusive.mono (e : Exclusive A h) (r : q ⊆ h) : Exclusive A q :=
  fun t s a i b c j d f => e t s a i (r b) c j (r d) f

omit [Fintype I] [DecidableEq I] in
theorem copy_exclusive (E : Matrix T T K) (F : Matrix T V K) (B : Matrix V V K)
    (a : Heads g) (j : I) (n : ∀ i ∈ h, g i = j) :
    Exclusive (copies (Port.hub a) E F B) h := by
  intro t s r i m u k y w
  unfold copies at r
  rw [Port.packed] at r
  apply (Port.distinct_iff.mp r.1).1 u w
  exact congrArg (fun i => (a i).val) ((n i m).trans (n k y).symm)

def prefer : Option (Win T V) → Option (Win T V) → Option (Win T V)
  | none,y => y
  | x,none => x
  | some x,some y => if y.length < x.length then some y else some x

omit [DecidableEq T] in
theorem either (e : Exclusive A (q₁ ∪ q₂))
    (n : Eligible A p ((q₁ ∪ q₂) ∪ l) t s) :
    Eligible A p (q₁ ∪ l) t s ∨ Eligible A p (q₂ ∪ l) t s := by
  by_cases a : s ⊆ q₁ ∪ l
  · exact Or.inl ⟨n.1,a,n.2.2⟩
  obtain ⟨i,v,w⟩ := not_subset.mp a
  have m : i ∈ q₁ ∪ q₂ := (mem_union.mp (n.2.1 v)).resolve_right
    (fun k => w (mem_union_right _ k))
  have y := (mem_union.mp m).resolve_left (fun k => w (mem_union_left _ k))
  refine Or.inr ⟨n.1,?_,n.2.2⟩
  intro j b
  rcases mem_union.mp (n.2.1 b) with r|r
  · exact mem_union_left _ (e t s n.2.2.2 _ m v _ r b ▸ y)
  exact mem_union_right _ r

omit [DecidableEq T] [DecidableEq V] in
theorem Eligible.mono (n : Eligible A p q t s) (r : q ⊆ h) : Eligible A p h t s :=
  ⟨n.1,n.2.1.trans r,n.2.2⟩

theorem prefer_ok (e : Exclusive A (q₁ ∪ q₂))
    (m : Correct A p (q₁ ∪ l) x) (n : Correct A p (q₂ ∪ l) y) :
    Correct A p ((q₁ ∪ q₂) ∪ l) (prefer x y) := by
  have l₁ : q₁ ∪ l ⊆ (q₁ ∪ q₂) ∪ l := union_subset_union (subset_union_left ..) (Subset.refl _)
  have l₂ : q₂ ∪ l ⊆ (q₁ ∪ q₂) ∪ l := union_subset_union (subset_union_right ..) (Subset.refl _)
  rcases x with _|x <;> rcases y with _|y
  · intro t s h
    exact (either e h).elim (m t s) (n t s)
  · obtain ⟨a,b,c,d,f⟩ := n
    exact ⟨a.mono l₂,b,c,d,fun t s h => f t s ((either e h).resolve_left (m t s))⟩
  · obtain ⟨a,b,c,d,f⟩ := m
    exact ⟨a.mono l₁,b,c,d,fun t s h => f t s ((either e h).resolve_right (n t s))⟩
  obtain ⟨a,b,c,d,f⟩ := m
  obtain ⟨r,w,o,z,u⟩ := n
  simp only [prefer]
  split
  next h =>
    exact ⟨r.mono l₂,w,o,z,fun t s a => (either e a).elim (fun k => h.le.trans (f t s k))
      (u t s)⟩
  next h =>
    exact ⟨a.mono l₁,b,c,d,fun t s a => (either e a).elim (f t s)
      (fun k => (le_of_not_gt h).trans (u t s k))⟩

end Match

end
end FastLDMI.DTree
