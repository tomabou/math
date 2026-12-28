import GMP.Cluster.Inorder.Zone

/-!
# Inorder coverage and the ancestor test
-/

namespace GMP.Cluster.Inorder

open GMP.Cluster.Order

variable {N K H i j k x : ℕ} {s : Store}

structure Located (s : Store) (K i x j : ℕ) : Prop where
  valid : Valid K j
  hit : pos s j = x
  contains : ancestor s i j
  below : j = i ∨ (node s i).depth < (node s j).depth

theorem Located.here (hi : Valid K i) (eq : pos s i = x) : Located s K i x i :=
  ⟨hi,eq,ancestor.refl _ _,.inl rfl⟩

theorem Located.up (a : Located s K j x k) (h : Layout s N K H)
    (hi : Valid K i) (hj : Valid K j) (b : branchAt s i j) (inside : ancestor s i j) :
    Located s K i x k := by
  refine ⟨a.valid,a.hit,inside.trans a.contains,.inr ?_⟩
  have dep := (h.below i hi j hj b).2
  rcases a.below with rfl|lt
  · rw [dep]; exact Nat.lt_succ_self _
  exact (Nat.lt_succ_self _).trans (dep.symm.trans_lt lt)

theorem locate (h : Layout s N K H) (hi : Valid K i) (z : Zone s i x) :
    ∃ j, Located s K i x j := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rcases le_or_gt i N with small|big
    · exact ⟨i,.here hi (zone_leaf h ⟨hi.1,small⟩ z).symm⟩
    have q := h.junction i big hi.2
    rcases lt_trichotomy x (pos s i) with l|eq|r
    · obtain ⟨j,a⟩ := ih _ (q.left_lt h hi) q.left (z.left q l)
      exact ⟨j,a.up h hi q.left (.inl rfl) (q.left_inside h)⟩
    · exact ⟨i,.here hi eq.symm⟩
    obtain ⟨j,a⟩ := ih _ (q.right_lt h hi) q.right (z.right q r)
    exact ⟨j,a.up h hi q.right (.inr rfl) (q.right_inside h)⟩

theorem order (h : Layout s N K H) : Permutes K (pos s) := by
  refine ⟨fun _ hi => (zone_pos h hi).valid h hi,?_⟩
  intro x hx
  obtain ⟨i,u⟩ := locate h h.top_valid (.root h hx)
  exact ⟨i,u.valid,u.hit⟩

theorem Zone.located (z : Zone s i (pos s j)) (h : Layout s N K H) (hi : Valid K i)
    (hj : Valid K j) : Located s K i (pos s j) j := by
  obtain ⟨k,u⟩ := locate h hi z
  exact (order h).injective u.valid hj u.hit ▸ u

theorem zone_iff (h : Layout s N K H) (hi : Valid K i) (hj : Valid K j) :
    Zone s i (pos s j) ↔ ancestor s i j :=
  ⟨fun z => (z.located h hi hj).contains,(zone_pos h hj).up⟩

theorem depth_eq (h : Layout s N K H) (hi : Valid K i) (hj : Valid K j)
    (a : ancestor s i j) (le : (node s j).depth ≤ (node s i).depth) : i = j :=
  (((zone_pos h hj).up a).located h hi hj).below.elim Eq.symm (fun gt => (gt.not_ge le).elim)

end GMP.Cluster.Inorder
