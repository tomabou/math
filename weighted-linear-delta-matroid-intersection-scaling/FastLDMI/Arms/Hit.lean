import FastLDMI.Arms.Pour

/-! # Necessary conditions for a two-probe test to cross a split -/
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms
open Polar

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {h : V → V}
    {B : Matrix V V K} {s t u : Finset V} {f g a b : V → K}

namespace hit
omit [DecidableEq V]

theorem flip (m : hit h B s f g) : hit h B s g f := by
  obtain ⟨q,k,w,v⟩ := m; exact ⟨q,k,w,test_swap.mp v⟩

theorem mono (m : hit h B s f g) (k : s ⊆ t) : hit h B t f g := by
  obtain ⟨q,r,w,v⟩ := m; exact ⟨_,r.trans k,w,v⟩

theorem nonzero (m : hit h B s f g) (n : ∀ i ∈ s, f i = 0) : False := by
  obtain ⟨q,k,_,w⟩ := m
  have v := w 0 1 0 (fun _ _ => rfl) (dotProduct_zero _) (dotProduct_zero _)
    (fun i l => by simp [n i (k l)])
  exact one_ne_zero v.2.1

theorem indep (m : hit h B s f g) (c : K) (n : ∀ i ∈ s, f i = c * g i) : False := by
  obtain ⟨q,k,_,w⟩ := m
  have v := w 0 1 (-c) (fun _ _ => rfl) (dotProduct_zero _) (dotProduct_zero _)
    (fun i l => by simp [n i (k l)])
  exact one_ne_zero v.2.1

end hit

theorem Cross.cases (c : Cross B s t a b) (l : Clean h B s) (r : Clean h B t)
    (m : hit h B (s ∪ t) f g) :
    hit h B s f g ∨ hit h B t f g ∨
    (hit h B s a f ∧ hit h B t b g) ∨ (hit h B s a g ∧ hit h B t b f) := by
  obtain ⟨q,k,w,z⟩ := m
  have e : q ∩ s ∪ q ∩ t = q := by rw [← inter_union_distrib_left,inter_eq_left.mpr k]
  by_cases p : (q ∩ s).Nonempty
  · by_cases y : (q ∩ t).Nonempty
    · have x := w.meet l.whole
      have j := w.meet r.whole
      have d := l.broken inter_subset_right x p
      have u := r.broken inter_subset_right j y
      have v := c.restrict (u := q ∩ s) (v := q ∩ t) inter_subset_right inter_subset_right
      have n := (v.factor (u := f) (v := g) d u).mp (by rwa [e])
      rw [wedge_dot] at n
      by_cases k₁ : (f ⬝ᵥ echo B (q ∩ s) a) * (g ⬝ᵥ echo B (q ∩ t) b) ≠ 0
      · obtain ⟨m₁,m₂⟩ := mul_ne_zero_iff.mp k₁
        exact .inr (.inr (.inl ⟨⟨_,inter_subset_right,x,(d.signal _ _).mpr m₁⟩,
          _,inter_subset_right,j,(u.signal _ _).mpr m₂⟩))
      rw [not_not.mp k₁,zero_sub,neg_ne_zero] at n
      obtain ⟨m₁,m₂⟩ := mul_ne_zero_iff.mp n
      exact .inr (.inr (.inr ⟨⟨_,inter_subset_right,x,(d.signal _ _).mpr m₂⟩,
        _,inter_subset_right,j,(u.signal _ _).mpr m₁⟩))
    rw [not_nonempty_iff_eq_empty.mp y,union_empty] at e
    exact .inl ⟨q,inter_eq_left.mp e,w,z⟩
  rw [not_nonempty_iff_eq_empty.mp p,empty_union] at e
  exact .inr (.inl ⟨q,inter_eq_left.mp e,w,z⟩)

end FastLDMI.Arms
