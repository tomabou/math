import NR53.TwoBases
import NR53.Completion
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! The algebra of changing one color of a set at a time. -/
set_option autoImplicit false
namespace NR53
open Finset

variable {I L : Type} [DecidableEq I] [DecidableEq L]

def piece (c : I → L) (k : L) (s : Finset I) : Finset I :=
  s.filter (fun i => c i = k)

def swapPart (c : I → L) (k : L) (s t : Finset I) : Finset I :=
  (s.filter (fun i => ¬ c i = k)) ∪ piece c k t

variable {c : I → L} {k : L} {s t : Finset I} {i : I}

omit [DecidableEq I] in
@[simp] theorem mem_piece : i ∈ piece c k s ↔ i ∈ s ∧ c i = k := by simp [piece]

@[simp] theorem mem_swapPart :
    i ∈ swapPart c k s t ↔ (i ∈ s ∧ c i ≠ k) ∨ (i ∈ t ∧ c i = k) := by
  simp [swapPart]

omit [DecidableEq I] in
theorem piece_sub : piece c k s ⊆ s := filter_subset _ _

omit [DecidableEq I] in
theorem sum_piece [Fintype L] {M : Type} [AddCommMonoid M]
    (c : I → L) (s : Finset I) (f : I → M) :
    ∑ k, ∑ i ∈ piece c k s, f i = ∑ i ∈ s, f i :=
  sum_fiberwise s c f

omit [DecidableEq I] in
theorem sum_piece_card [Fintype L] (c : I → L) (s : Finset I) :
    ∑ k, (piece c k s).card = s.card := by
  simpa only [sum_const,smul_eq_mul,mul_one, Nat.cast_id] using
    sum_piece c s (fun _ => (1:ℕ))

omit [DecidableEq I] in
theorem swap_disjoint (c : I → L) (k : L) (s t : Finset I) :
    Disjoint (s.filter (fun i => ¬ c i = k)) (piece c k t) := by
  exact disjoint_left.mpr (fun _ a b => (mem_filter.mp a).2 (mem_piece.mp b).2)

theorem card_swap (c : I → L) (k : L) (s t : Finset I) :
    (swapPart c k s t).card + (piece c k s).card =
      s.card + (piece c k t).card := by
  rw [swapPart,card_union_of_disjoint (swap_disjoint c k s t)]
  have h := card_filter_add_card_filter_not (s := s) (fun i => c i = k)
  unfold piece
  omega

theorem sum_swap (c : I → L) (k : L) (s t : Finset I) (f : I → ℤ) :
    (∑ i ∈ swapPart c k s t, f i) - ∑ i ∈ s, f i =
    (∑ i ∈ piece c k t, f i) - ∑ i ∈ piece c k s, f i := by
  rw [swapPart,sum_union (swap_disjoint c k s t)]
  have h := sum_filter_add_sum_filter_not s (fun i => c i = k) f
  unfold piece
  omega

theorem sum_swap_delta [Fintype L] (c : I → L) (s t : Finset I) (f : I → ℤ) :
    ∑ k, ((∑ i ∈ swapPart c k s t, f i) - ∑ i ∈ s, f i) =
    (∑ i ∈ t, f i) - ∑ i ∈ s, f i := by
  simp only [sum_swap,sum_sub_distrib,sum_piece]

theorem sdiff_swap (c : I → L) (k : L) (s t : Finset I) :
    s \ swapPart c k s t = piece c k (s \ t) := by
  ext i
  by_cases h : c i = k <;> simp [h]

theorem swap_sdiff (c : I → L) (k : L) (s t : Finset I) :
    swapPart c k s t \ s = piece c k (t \ s) := by
  ext i
  by_cases h : c i = k <;> simp [h]

theorem swap_of_subset (c : I → L) (k : L) (h : t ⊆ s) :
    swapPart c k s t = s \ piece c k (s \ t) := by
  ext i
  have hh : i ∈ t → i ∈ s := fun hi => h hi
  by_cases e : c i = k <;> simp [e]
  tauto

/-- If no block has too many axes, summation forces equality in each block. -/
theorem saturated {L : Type} [Fintype L] {a b : L → ℕ}
    (le : ∀ k, a k ≤ b k) (total : ∑ k, a k = ∑ k, b k) (k : L) :
    a k = b k := by
  by_contra ne
  have strict := sum_lt_sum (s := univ) (f := a) (g := b) (fun i _ => le i)
    ⟨k,mem_univ _,lt_of_le_of_ne (le k) ne⟩
  exact (ne_of_lt strict) total

end NR53
