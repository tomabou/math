import Rank2.UniformForest.Posting

/-! The two combinatorial facts needed for the logical guards hold
for every reachable journal. The proof here does not require any
field values when an arbitrary edge answer is supplied. -/
set_option autoImplicit false
namespace Rank2.UniformForest
open UniformDense (Post Same tick pass fill fillW fill_ok)
variable {α β : Type} {n m p q k t w b u : ℕ}


open Forest Online Circuit
namespace Exterior

variable {Y : Memory m p} {J : Journal Y} {S : Y.Stamps} {L : Expansion m p}
    {A : Wire} {c d : ℕ} {D : Sheet m}

structure Law (J : Journal Y) : Prop where
  proper : J.Proper
  selected : ∀ i ∈ J.processed, Y.forest.selected i = true

namespace Law
open scoped Classical

theorem of_valid {K : Type} [Field K]
    {C : Internal.Mid m K} {R : EntryTable m p K} {v u : Probe p K}
    (h : J.Valid C R v u) : Law J := ⟨h.proper,h.selected⟩

theorem legal (h : Law J) (a : J.Posted S)
    (hi : Inside Y.forest.active L.region) : Outline.Permit J L S := by
  refine ⟨hi,fun j => ?_⟩
  have selected : ∀ i, J.assigned i = true → Y.forest.selected i = true :=
    fun i hi => h.selected i (of_decide_eq_true hi)
  refine ⟨Y.clear,Y.inside,selected,?_,?_,?_⟩
  · intro i hi
    have hn : i ∈ J.inner := of_decide_eq_true hi
    exact ⟨decide_eq_true (Finset.mem_union_left _ hn),a.internal i hn⟩
  · intro i j hj hi
    have he : i ∉ J.processed := by
      intro hp
      have hm := Y.clear i (h.selected i hp) j hj
      rw [hi] at hm
      contradiction
    obtain ⟨s,hh⟩ := Y.held i j hi hj
    change (S i).locked = true
    rw [a.untouched _ he,hh]
    rfl
  · intro i hi
    apply Stamp.occupied (s := S i)
    by_cases he : i ∈ J.processed
    · exact a.occupied i he
    rw [a.untouched i he]
    intro hh
    have hf := hi.resolve_right fun h => he (of_decide_eq_true h)
    rw [(Y.free i).mpr hh] at hf
    contradiction

theorem loyal (h : Law J) (a : J.Posted S) (P : Draft J) (hp : P.S = S) : P.Loyal := by
  intro i hi
  have hn : i ∉ J.processed := by
    intro hh
    rw [(Y.free i).mp (h.selected i hh)] at hi
    contradiction
  change (P.S i).locked = true
  rw [hp,a.untouched _ hn]
  exact hi

end Law
end Exterior
end Rank2.UniformForest
