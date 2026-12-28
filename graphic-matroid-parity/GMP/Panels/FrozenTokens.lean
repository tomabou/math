import GMP.Panels.FrozenDormant

/-!
# Original unit candidates on a single date

Charge one for each direct selected endpoint at target level and
one for each active child bud at that level. Keep in reserve the
full gain of any active child reaching the target.
-/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u : ℕ} {y : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}

open FoldPrice

def ends (f : ℕ) (e : Node n m × Node n m) : Finset (Node n m) :=
  (if f = h.level e.1 then {e.1} else ∅) ∪ (if f = h.level e.2 then {e.2} else ∅)

def buds (Q : UMP.Selection m) (f j : ℕ) : Finset (Node n m) :=
  if h.used Q j ∧ f = h.level (h.bud j) then {h.bud j} else ∅

noncomputable def tokens (i : ℕ) (Q : UMP.Selection m) :=
  let f := h.target i Q
  (h.exposedEdges i (h.support ∅ Q).real).biUnion (h.ends f) ∪
    (h.children i).biUnion (h.buds Q f)

def reaches (i : ℕ) (Q : UMP.Selection m) (j : ℕ) :=
  h.used Q j ∧ h.target j Q = h.target i Q

instance (i : ℕ) (Q : UMP.Selection m) (j : ℕ) : Decidable (h.reaches i Q j) := by
  unfold reaches
  infer_instance

def reserve (i : ℕ) (Q : UMP.Selection m) (j : ℕ) :=
  if h.reaches i Q j then h.gainAt i (h.target i Q) Q j else 0

theorem toll (hi : h.family.keep k i) (f : ℕ)
    (m : e ∈ h.exposedEdges i (h.support ∅ Q).real) :
    ((h.ends f e).card : ℤ) ≤ h.pulse i f e := by
  obtain ⟨a,b⟩ := mem_filter.mp m
  rw [h.pulse_real hi b ((h.admissible (empty_subset _) Q).real_levels e a),ends]
  apply le_trans (Int.ofNat_le.mpr (card_union_le _ _))
  split_ifs <;> simp

theorem held (i : ℕ) (Q : UMP.Selection m) (j : ℕ) : 0 ≤ h.reserve i Q j := by
  unfold reserve
  split
  · exact h.gain_nonneg _ _ _ _
  · exact le_rfl

theorem incoming (hi : h.family.keep k i) (m : j ∈ h.children i)
    (ne : h.bud j ∈ h.members i) : h.level (h.bud j) + h.base j = h.day i := by
  obtain ⟨hj,sub,_⟩ := h.mem_children.mp m
  obtain ⟨a,b,c⟩ := h.split hj.1
  have direct : h.direct i (h.tip j) (h.bud j) := by
    refine ⟨sub.1 b,ne,?_⟩
    intro u mu t
    obtain rfl : u = j := by
      by_contra no
      exact disjoint_left.mp (h.child_disjoint mu m no) t b
    exact c
  have price := h.direct_level hi direct
  have eq := (h.admissible (empty_subset _) ∅).dummy_levels _ a
  rw [eq] at price
  change h.level (h.bud j) + h.level (h.tip j) = _
  omega

end GMP.Panels.FrozenChart
