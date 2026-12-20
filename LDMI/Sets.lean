import LDMI.Matching
import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open Finset
open scoped symmDiff

namespace LDMI

variable {V W : Type*} [DecidableEq V] {s t u : Finset V}

lemma card_xor (s t : Finset V) :
    (s ∆ t).card + 2 * (s ∩ t).card = s.card + t.card := by
  have hd : Disjoint (s \ t) (t \ s) := by grind
  change ((s \ t) ∪ (t \ s)).card + _ = _
  rw [card_union_of_disjoint hd]
  have h1 := card_sdiff_add_card_inter s t
  have h2 := card_sdiff_add_card_inter t s
  rw [inter_comm] at h2
  omega

lemma parity_xor (s t : Finset V) :
    (s ∆ t).card % 2 = (s.card + t.card) % 2 := by
  have := card_xor s t
  omega

lemma parity_xor_even (s : Finset V) (h : t.card % 2 = 0) :
    (s ∆ t).card % 2 = s.card % 2 := by rw [parity_xor]; omega

lemma xor_inter (s t u : Finset V) :
    (s ∆ t) ∩ u = (s ∩ u) ∆ (t ∩ u) := by ext; grind

lemma parity_inter_xor (s t u : Finset V) (h : (t ∩ u).card % 2 = 0) :
    ((s ∆ t) ∩ u).card % 2 = (s ∩ u).card % 2 := by
  rw [xor_inter, parity_xor_even _ h]

lemma parity_insert {x : V} (hx : x ∉ s) (u : Finset V) :
    ((insert x s) ∩ u).card = (s ∩ u).card + (if x ∈ u then 1 else 0) := by
  split
  · rw [show insert x s ∩ u = insert x (s ∩ u) by ext; grind,
        card_insert_of_notMem (by grind)]
  · rw [show insert x s ∩ u = s ∩ u by ext; grind, Nat.add_zero]

lemma xor_cancel (s t : Finset V) : s ∆ (s ∆ t) = t := by ext; grind
lemma xor_subset (h : t ⊆ s) : s ∆ t = s \ t := by ext; grind
lemma xor_union (d : Disjoint s t) : s ∆ t = s ∪ t := Finset.symmDiff_eq_union d

variable [AddCommGroup W]

/-- Sign change associated with a principal pivot. -/
def change (s : Finset V) (a : V → W) (i : V) : W := if i ∈ s then -a i else a i

lemma sum_change (s t : Finset V) (a : V → W) :
    ∑ i ∈ t, change s a i = (∑ i ∈ s ∆ t, a i) - ∑ i ∈ s, a i := by
  have e : t = (t \ s) ∪ (s ∩ t) := by ext; grind
  have u : Disjoint (t \ s) (s ∩ t) := by grind
  have v : Disjoint (s \ t) (t \ s) := by grind
  have h1 : ∑ i ∈ t \ s, change s a i = ∑ i ∈ t \ s, a i :=
    sum_congr rfl fun i hi => if_neg (mem_sdiff.mp hi).2
  have h2 : ∑ i ∈ s ∩ t, change s a i = -∑ i ∈ s ∩ t, a i := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun i hi => if_pos (mem_inter.mp hi).1
  have hs := sum_sdiff (f := a) (inter_subset_left (s₁ := s) (s₂ := t))
  rw [show s \ (s ∩ t) = s \ t by ext; grind] at hs
  calc
    _ = (∑ i ∈ t \ s, a i) + -∑ i ∈ s ∩ t, a i := by
      rw [← h1, ← h2, ← sum_union u, ← e]
    _ = _ := by
      change _ = (∑ i ∈ (s \ t) ∪ (t \ s), a i) - _
      rw [sum_union v, ← hs, add_sub_add_left_eq_sub, sub_eq_add_neg]

lemma Paired.sum_eq {m : V → V} (h : Paired m s) {a b : V → W}
    (hs : ∀ i ∈ s, a i + a (m i) = b i + b (m i)) :
    ∑ i ∈ s, a i = ∑ i ∈ s, b i := by
  refine h.induction (p := fun t => (∀ i ∈ t, a i + a (m i) = b i + b (m i)) →
      ∑ i ∈ t, a i = ∑ i ∈ t, b i) (by simp) ?_ hs
  intro x t hx hy hn _ _ ih he
  have hxt : x ∉ insert (m x) t := by grind
  have hh := he x (mem_insert_self ..)
  simp only [sum_insert hxt, sum_insert hy, ← add_assoc, hh, ih (fun i hi => he i (by grind))]

omit [DecidableEq V] in
lemma Paired.sum_zero {m : V → V} (h : Paired m s) {a : V → W}
    (hs : ∀ i ∈ s, a i + a (m i) = 0) : ∑ i ∈ s, a i = 0 :=
  sum_involution (fun x _ => m x) hs (fun _ hi _ => h.ne hi)
    (fun _ hi => h.mem hi) (fun _ hi => h.inv hi)

omit [DecidableEq V] in
lemma Paired.sum_map {m : V → V} (h : Paired m s) (a : V → W) :
    ∑ i ∈ s, a (m i) = ∑ i ∈ s, a i :=
  sum_nbij' m m (fun _ hi => h.mem hi) (fun _ hi => h.mem hi)
    (fun _ hi => h.inv hi) (fun _ hi => h.inv hi) (fun _ _ => rfl)

end LDMI
