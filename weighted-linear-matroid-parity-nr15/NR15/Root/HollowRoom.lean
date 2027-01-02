import NR15.Root.HollowResolve

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Hollow
open NR53 NR15.Run Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur

variable {F I O J : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I] [Fintype J]
    [Fintype O] {K B : Matrix I I F} {S T U Q R : Finset I}
    {f g h x y a b c p z : I → F} {r : F} {i k : I}
    {v : J → I → F} {u : O → I → F} {d : J → F} {H : Matrix O J F}

variable {E : J → Finset I} {s : J → I → F}

/-- Unit test on a column compartment. A terminal compartment is a
singleton with zero probe. -/
def Unseen (E : Finset I) (s x : I → F) := On E x ∧ s ⬝ᵥ x = 0

structure Rooms (K : Matrix I I F) (Q : Finset I)
    (E : J → Finset I) (s : J → I → F) (u : O → I → F) : Prop where
  inside : ∀ j, E j ⊆ Q
  apart : Pairwise (fun i j => Disjoint (E i) (E j))
  own : ∀ j y, Unseen (E j) (s j) y → mark u y = 0
  each : ∀ y, On Q y → mark u y = 0 → ∀ j, s j ⬝ᵥ trim (E j) y = 0
  cover : ∀ y, On Q y → mark u y = 0 → ∀ i ∈ Q, (∀ j, i ∉ E j) → y i = 0
  wall : ∀ i j, i ≠ j → ∀ x y, Unseen (E i) (s i) x → Unseen (E j) (s j) y →
    link K x y = 0

theorem Rooms.expand (b : Rooms K Q E s u) (h : On Q x) (a : mark u x = 0) :
    x = ∑ j, trim (E j) x := by
  classical
  ext i
  rw [Finset.sum_apply]
  by_cases m : ∃ j, i ∈ E j
  · obtain ⟨j,q⟩ := m
    rw [sum_eq_single_of_mem j (mem_univ _), trim_in q]
    exact fun l _ e => trim_on _ _ _ (fun r => disjoint_left.mp (b.apart e) r q)
  push Not at m
  rw [sum_eq_zero fun j _ => trim_on _ _ _ (m j)]
  by_cases p : i ∈ Q
  · exact b.cover x h a i p m
  exact h _ p

theorem Rooms.focus (b : Rooms K Q E s u) (h : On Q x) (a : mark u x = 0)
    {j : J} (q : Unseen (E j) (s j) y) :
    link K y x = link K y (trim (E j) x) := by
  classical
  calc
    _ = link K y (∑ l, trim (E l) x) := by rw [← b.expand h a]
    _ = ∑ l, link K y (trim (E l) x) := by rw [link,mulVec_sum,dotProduct_sum]; rfl
    _ = _ := by
      rw [sum_eq_single_of_mem j (mem_univ _)]
      exact fun l _ r => b.wall j _ (Ne.symm r) _ _ q ⟨trim_on _ _,b.each x h a l⟩

theorem Rooms.piece (b : Rooms K Q E s u) (z : Kernel K Q u x) (j : J) :
    Unseen (E j) (s j) (trim (E j) x) ∧
    ∀ y, Unseen (E j) (s j) y → link K y (trim (E j) x) = 0 := by
  refine ⟨⟨trim_on _ _,b.each _ z.1 z.2.1 _⟩,fun y h => ?_⟩
  rw [← b.focus z.1 z.2.1 h]
  exact z.2.2 _ (h.1.mono (b.inside j)) (b.own _ _ h)

end NR15.Root.Hollow
