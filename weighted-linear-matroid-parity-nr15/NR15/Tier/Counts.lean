import NR15.Tier.Merge

/-! Exact accounting for the label sets at a merge, including the
number of row labels after restoring both endpoints of every edge. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Incidence.Merge
open Finset
variable {C E I M : Type} [Fintype C] [Fintype E] [DecidableEq C] [DecidableEq E]
  [DecidableEq I] [AddCommMonoid M] (m : Merge C E I)

def joins (c : C) := (m.part c).image (fun e => m.edge e (m.owner c e))

theorem split_disjoint (c : C) : Disjoint (m.retained c) (m.joins c) := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨e,_,rfl⟩ := mem_image.mp hy
  exact (mem_sdiff.mp hx).2 (m.mem_edgeSet.mpr ⟨_,_,rfl⟩)

theorem combined_disjoint : Disjoint (univ.biUnion m.retained) m.edgeSet := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨c,_,h⟩ := mem_biUnion.mp hx
  exact (mem_sdiff.mp h).2 hy

theorem injective_edge : Function.Injective (fun p : E × Bool => m.edge p.1 p.2) := by
  rintro ⟨e,a⟩ ⟨f,b⟩ eq
  change m.edge e a = m.edge f b at eq
  exact Prod.ext (m.unique _ _ _ _ eq) ((m.side e a).symm.trans
    ((congrArg m.col eq).trans (m.side f b)))

theorem edge_sum (w : Finset I → M) :
    ∑ x ∈ m.edgeSet, w x = ∑ e, (w (m.edge e false) + w (m.edge e true)) := by
  rw [edgeSet,sum_image m.injective_edge.injOn,Fintype.sum_prod_type]
  simp [add_comm]

variable [Nonempty E] [Nonempty C]

theorem split (c : C) : m.labels c = m.retained c ∪ m.joins c := by
  ext x
  constructor
  · intro h
    by_cases p : x ∈ m.edgeSet
    · obtain ⟨e,a,rfl⟩ := m.mem_edgeSet.mp p
      obtain ⟨he,rfl⟩ := m.old_endpoint h
      exact mem_union_right _ (mem_image_of_mem _ he)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨h,p⟩)
  · intro h
    rcases mem_union.mp h with t | t
    · exact (mem_sdiff.mp t).1
    · obtain ⟨e,he,rfl⟩ := mem_image.mp t
      exact m.inside _ _ he

theorem source_sum (c : C) (w : Finset I → M) :
    ∑ x ∈ m.labels c, w x = ∑ x ∈ m.retained c, w x +
      ∑ e ∈ m.part c, w (m.edge e (m.owner c e)) := by
  rw [m.split c,sum_union (m.split_disjoint c),joins,sum_image]
  exact fun _ _ _ _ h => m.unique _ _ _ _ h

theorem target_sum (w : Finset I → M) :
    ∑ x ∈ m.combined, w x = ∑ c, ∑ x ∈ m.retained c, w x +
      ∑ e, (w (m.edge e false) + w (m.edge e true)) := by
  rw [combined,sum_union m.combined_disjoint,m.edge_sum,sum_biUnion]
  exact fun _ _ _ _ => m.separate

omit [Nonempty E] [Nonempty C] in
theorem root_size : m.root.card = ∑ c, (m.block c).card := by
  rw [root, card_biUnion]
  exact fun _ _ _ _ => m.sep _ _

theorem size (h : ∀ c, (m.labels c).card = 2*(m.block c).card) :
    m.combined.card = 2*m.root.card := by
  have eq (c : C) : (m.labels c).card = (m.retained c).card + 2 := by
    simpa [m.cycle.rows] using m.source_sum c (fun _ => (1:ℕ))
  have a := sum_congr (s₁ := (univ : Finset C)) rfl (fun c _ => (eq c).symm.trans (h c))
  rw [sum_add_distrib, ← mul_sum, ← m.root_size] at a
  rw [← a]
  simpa [m.cycle.size] using m.target_sum (fun _ => (1:ℕ))

def mark (x : Finset I) := if m.col x = false then 1 else 0

theorem marked (s : Finset (Finset I)) :
    ∑ x ∈ s, m.mark x = (rows m.col s).card := by
  simp only [rows,mark,card_filter]

theorem source_rows (c : C) :
    (rows m.col (m.labels c)).card + m.geometry.colCost c =
      (rows m.col (m.retained c)).card + 2 := by
  have cover (e : E) :
      m.mark (m.edge e (m.owner c e)) + (m.geometry.owner c e).toNat = 1 := by
    change m.mark (m.edge e (m.owner c e)) + (m.owner c e).toNat = 1
    cases q : m.owner c e <;> simp [mark,m.side]
  rw [← m.marked,m.source_sum,m.marked, add_assoc,Geometry.colCost,← sum_add_distrib]
  simp [cover,m.cycle.rows]

theorem row_total :
    (rows m.col m.combined).card + Fintype.card C =
      (∑ c, (rows m.col (m.labels c)).card) + m.geometry.totalCost := by
  have a := sum_congr (s₁ := (univ : Finset C)) rfl (fun c _ => m.source_rows c)
  rw [sum_add_distrib,sum_add_distrib] at a
  rw [← m.marked, m.target_sum, Geometry.totalCost, a]
  simp_rw [m.marked]
  simp [mark, m.side, m.cycle.size] <;> omega

end NR15.Tier.Incidence.Merge
