import SEDC.GraphRecovery

/-!
# The vertex-list interpretation of the output

An independent formulation uses a duplicate-free list of vertices, with
a directed edge from each entry to the next and from the last back to
the first. The equivalence below identifies the edges as well as the
length. In particular, going around an odd cycle twice cannot qualify.
-/

set_option autoImplicit false

namespace SEDC
open Equiv Equiv.Perm

variable {n : ℕ} {G H : Graph n} {σ : Perm (Fin n)} {l : List (Fin n)}

/-- The closing edge uses the same modular successor as all other edges. -/
def CycleList (G : Graph n) (l : List (Fin n)) : Prop :=
  2 ≤ l.length ∧ Even l.length ∧ l.Nodup ∧
    ∀ i (hi : i < l.length),
      G l[i] (l[(i+1) % l.length]'(Nat.mod_lt _ (i.zero_le.trans_lt hi))) = true

theorem CycleList.length_eq (h : CycleList G l) :
    l.formPerm.support.card = l.length := by
  have hs (x : Fin n) : l ≠ [x] := by
    intro he
    have := h.1
    simp [he] at this
  rw [List.support_formPerm_of_nodup _ h.2.2.1 hs, List.toFinset_card_of_nodup h.2.2.1]

theorem CycleList.evenCycle (h : CycleList G l) : EvenCycle G l.formPerm := by
  have hcard := h.length_eq
  obtain ⟨hl, he, hn, ha⟩ := h
  refine ⟨?_, hcard.symm ▸ he, ?_⟩
  · have hp : 0 < l.length := by omega
    have hm : l[0] ∈ l := List.getElem_mem hp
    refine ⟨l[0], (List.formPerm_apply_mem_ne_self_iff l hn _ hm).mpr hl, ?_⟩
    intro b hb
    exact hn.isCycleOn_formPerm.2 hm (List.mem_of_formPerm_apply_ne hb)
  · intro b hb
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_of_formPerm_apply_ne hb)
    rw [List.formPerm_apply_getElem l hn i hi]
    exact ha i hi

theorem CycleList.edges (h : CycleList G l) (a b : Fin n) :
    cycleEdges l.formPerm a b = true ↔
      ∃ (i : ℕ) (hi : i < l.length), l[i] = a ∧
        (l[(i+1) % l.length]'(Nat.mod_lt _ (i.zero_le.trans_lt hi))) = b := by
  rw [cycleEdges_iff]
  constructor
  · rintro ⟨ha, rfl⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_of_formPerm_apply_ne ha)
    exact ⟨i, hi, rfl, (List.formPerm_apply_getElem l h.2.2.1 i hi).symm⟩
  · rintro ⟨i, hi, rfl, rfl⟩
    exact ⟨(List.formPerm_apply_mem_ne_self_iff l h.2.2.1 _ (List.getElem_mem hi)).mpr h.1,
      List.formPerm_apply_getElem l h.2.2.1 i hi⟩

/-- The output matrix forgets exactly the choice of starting vertex. -/
theorem CycleList.same_edges_iff {l' : List (Fin n)} (h : CycleList G l) (h' : CycleList H l') :
    cycleEdges l.formPerm = cycleEdges l'.formPerm ↔ l.IsRotated l' := by
  rw [cycleEdges_injective.eq_iff, List.formPerm_eq_formPerm_iff h.2.2.1 h'.2.2.1]
  exact or_iff_left (fun ⟨hle, _⟩ => Nat.not_lt_of_ge hle h.1)

theorem EvenCycle.exists_list (h : EvenCycle G σ) :
    ∃ l, CycleList G l ∧ l.formPerm = σ ∧ l.length = σ.support.card := by
  obtain ⟨a, ha⟩ := h.1.nonempty_support
  have hc : σ.IsCycleOn σ.support := by
    rw [coe_support_eq_set_support]
    exact h.1.isCycleOn
  let l := List.iterate σ a σ.support.card
  have hlen : l.length = σ.support.card := List.length_iterate _ _ _
  have hmem (v : Fin n) : v ∈ l ↔ v ∈ σ.support := by
    simp only [l, List.mem_iterate, iterate_eq_pow]
    constructor
    · rintro ⟨i, _, rfl⟩
      exact hc.1.mapsTo.perm_pow _ ha
    · intro hv
      obtain ⟨i, hi, he⟩ := hc.exists_pow_eq ha hv
      exact ⟨i, hi, he.symm⟩
  have hn : l.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j he
    simp only [l, List.getElem_iterate, iterate_eq_pow] at he
    have hij : i.val % σ.support.card = j.val % σ.support.card :=
      (hc.pow_apply_eq_pow_apply ha).mp he
    rw [Nat.mod_eq_of_lt (i.isLt.trans_eq hlen), Nat.mod_eq_of_lt (j.isLt.trans_eq hlen)] at hij
    exact Fin.ext hij
  have hstep (i : ℕ) (hi : i < l.length) :
      σ l[i] = l[(i+1) % l.length]'(Nat.mod_lt _ (i.zero_le.trans_lt hi)) := by
    simp only [l, List.getElem_iterate, List.length_iterate, iterate_eq_pow]
    rw [← mul_apply, ← pow_succ']
    exact (hc.pow_apply_eq_pow_apply ha).mpr (Nat.mod_modEq _ _).symm
  refine ⟨l, ⟨h.bounds.1.trans hlen.ge, hlen.symm ▸ h.2.1, hn, ?_⟩, ?_, hlen⟩
  · intro i hi
    rw [← hstep i hi]
    exact h.2.2 _ (mem_support.mp ((hmem _).mp (List.getElem_mem hi)))
  · apply Equiv.ext
    intro v
    by_cases hv : v ∈ l
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
      exact (List.formPerm_apply_getElem l hn i hi).trans (hstep i hi).symm
    exact (List.formPerm_apply_of_notMem hv).trans
      (notMem_support.mp (mt (hmem v).mpr hv)).symm

/-- The two notions give exactly the same attainable lengths. -/
theorem exists_cycleList_iff (G : Graph n) (k : ℕ) :
    (∃ l, CycleList G l ∧ l.length = k) ↔
    (∃ σ, EvenCycle G σ ∧ σ.support.card = k) := by
  constructor
  · rintro ⟨l, hl, hk⟩
    exact ⟨l.formPerm, hl.evenCycle, hl.length_eq.trans hk⟩
  · rintro ⟨σ, hc, hk⟩
    obtain ⟨l, hl, _, he⟩ := hc.exists_list
    exact ⟨l, hl, he.trans hk⟩

/-- The solution predicate can be read entirely in terms of vertex lists
and the actual entries of the returned matrix. -/
theorem Solves.sequence (h : Solves G H) :
    ((¬∃ l, CycleList G l) ∧ H = emptyGraph n) ∨
    ∃ l, CycleList G l ∧ (∀ l', CycleList G l' → l.length ≤ l'.length) ∧
      ∀ a b : Fin n, H a b = true ↔
        ∃ (i : ℕ) (hi : i < l.length), l[i] = a ∧
          (l[(i+1) % l.length]'(Nat.mod_lt _ (i.zero_le.trans_lt hi))) = b := by
  rcases h with ⟨hne, he⟩ | ⟨σ, hc, hmin, he⟩
  · refine Or.inl ⟨?_, he⟩
    rintro ⟨l, hl⟩
    exact hne ⟨l.formPerm, hl.evenCycle⟩
  · obtain ⟨l, hl, hσ, hlen⟩ := hc.exists_list
    refine Or.inr ⟨l, hl, ?_, ?_⟩
    · intro l' hl'
      exact hlen.le.trans ((hmin _ hl'.evenCycle).trans hl'.length_eq.le)
    · rw [he, ← hσ]
      exact hl.edges

end SEDC
