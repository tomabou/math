import GMP.Time.Search.Positive

/-!
# Chains of positive ancestors

A leaf is a raw position or a recorded wall. Its ancestor set is
indexed by creation order. Omitting a row of zero gap copies the
whole chain, while retaining it adds just its smallest index.
-/

namespace GMP.Search.Cuts.Family

open GMP.Graphic UMP.HI Names Ordered.Input Finset

variable {V : Type} [DecidableEq V] {f : Family V} {t : State V Bit}
  {p : Token V} {x z b : V} {i j k a : ℕ}

def chain (f : Family V) (k : ℕ) (p : Token V) :=
  (Finset.range f.size).filter fun j =>
    (f.row j).round < f.limit k j ∧ f.support p ⊆ (f.row j).members ∧ p ≠ .wall j

theorem mem_chain : j ∈ f.chain k p ↔ f.keep k j ∧ f.above p j := by
  simp only [chain,mem_filter,mem_range,keep,above,and_assoc]

def outer (f : Family V) (k i : ℕ) := f.chain k (.wall i) = ∅

instance (f : Family V) (k i : ℕ) : Decidable (f.outer k i) := by unfold outer; infer_instance

variable [Fintype V] {c : Config V}

namespace Sound

variable (r : Sound f t)
include r

theorem no_chain (on : f.active p) (e : f.parent p = none) : f.chain k p = ∅ := by
  apply eq_empty_of_forall_notMem
  intro i mem
  obtain ⟨h,u⟩ := mem_chain.mp mem
  obtain ⟨_,eq,_⟩ := r.least p on i h.1 u
  rw [e] at eq
  contradiction

theorem linked (on : f.active p) (e : f.parent p = some i) (j : ℕ) (hj : j < f.size) :
    f.above p j ↔ j = i ∨ f.above (.wall i) j := by
  obtain ⟨hi,sub,ne⟩ := r.below p on i e
  constructor
  · intro h
    obtain ⟨a,eq,u⟩ := r.least p on j hj h
    obtain rfl := Option.some.inj (eq.symm.trans e)
    by_cases same : j = a
    · exact .inl same
    exact .inr ⟨u,fun z => same (Token.wall.inj z).symm⟩
  rintro (rfl|up)
  · exact ⟨sub,ne⟩
  obtain ⟨s,strict⟩ := (r.strict hi hj).mp up
  refine ⟨sub.trans s,?_⟩
  intro eq
  rw [eq] at sub
  exact strict sub

theorem next_chain (on : f.active p) (e : f.parent p = some i) :
    f.chain k p = if f.keep k i then insert i (f.chain k (.wall i)) else f.chain k (.wall i) := by
  ext j
  by_cases hi : f.keep k i
  · rw [ite_eq_left hi,mem_insert]
    by_cases eq : j = i
    · rw [eq]
      exact iff_of_true (mem_chain.mpr ⟨hi,(r.below p on i e).2⟩) (.inl rfl)
    rw [or_iff_right eq,mem_chain,mem_chain]
    exact and_congr_right fun h => (r.linked on e _ h.1).trans (or_iff_right eq)
  rw [ite_eq_right hi,mem_chain,mem_chain]
  exact and_congr_right fun h =>
    (r.linked on e _ h.1).trans (or_iff_right (show j ≠ i from fun eq => hi (eq ▸ h)))

theorem after (hi : i < f.size) (mem : j ∈ f.chain k (.wall i)) : i < j := by
  obtain ⟨hj,sub,ne⟩ := mem_chain.mp mem
  exact r.order _ hi _ hj.1 (fun h => ne (congrArg Token.wall h)) sub

theorem transit (_on : f.active p) (mem : i ∈ f.chain k p)
    (up : j ∈ f.chain k (.wall i)) : j ∈ f.chain k p := by
  obtain ⟨hi,sub,_⟩ := mem_chain.mp mem
  obtain ⟨hj,next⟩ := mem_chain.mp up
  obtain ⟨s,strict⟩ := (r.strict hi.1 hj.1).mp next
  refine mem_chain.mpr ⟨hj,sub.trans s,?_⟩
  intro e
  rw [e] at sub
  exact strict sub

end Sound

namespace Dated

variable (r : Dated f c t k)
include r

theorem by_index (on : f.active p) (one : i ∈ f.chain k p)
    (two : j ∈ f.chain k p) (le : i ≤ j) :
    (f.row i).members ⊆ (f.row j).members := by
  obtain ⟨z,hz⟩ := r.nonempty on
  obtain ⟨hi,h,_⟩ := mem_chain.mp one
  obtain ⟨hj,g,_⟩ := mem_chain.mp two
  rcases r.clock.laminar _ (r.member hi.1) _ (r.member hj.1) z (h hz) (g hz) with sub|rev
  · exact sub
  by_cases same : i = j
  · rw [same]
  exact ((r.order _ hj.1 _ hi.1 (Ne.symm same) rev).not_ge le).elim

theorem max_outer (on : f.active p) (h : (f.chain k p).Nonempty) :
    f.outer k ((f.chain k p).max' h) := by
  let j := (f.chain k p).max' h
  have mem : j ∈ f.chain k p := max'_mem _ h
  apply eq_empty_of_forall_notMem
  intro a up
  exact (r.after (mem_chain.mp mem).1.1 up).not_ge (le_max' _ _ (r.transit on mem up))

theorem outer_unique (hi : f.keep k i) (hj : f.keep k j)
    (ui : f.outer k i) (uj : f.outer k j) (z : V)
    (a : z ∈ (f.row i).members) (b : z ∈ (f.row j).members) : i = j := by
  by_contra ne
  rcases r.clock.laminar _ (r.member hi.1) _ (r.member hj.1) z a b with sub|rev
  · have h : j ∈ f.chain k (.wall i) :=
      mem_chain.mpr ⟨hj,sub,fun e => ne (Token.wall.inj e)⟩
    rw [show _ = ∅ from ui] at h
    exact notMem_empty _ h
  have h : i ∈ f.chain k (.wall j) :=
    mem_chain.mpr ⟨hi,rev,fun e => ne (Token.wall.inj e).symm⟩
  rw [show _ = ∅ from uj] at h
  exact notMem_empty _ h

theorem bud_out (hi : f.keep k i) (ui : f.outer k i) (hj : f.keep k j) :
    (f.row i).bud ∉ (f.row j).members := by
  intro inJ
  obtain ⟨_,pair,inI,out⟩ := r.records _ hi.1
  have diff : ((f.row i).tip,(f.row i).bud) ≠ ((f.row j).tip,(f.row j).bud) :=
    fun e => (r.records _ hj.1).2.2.2 (Prod.mk.inj e |>.2 ▸ inJ)
  have common := (r.others hj.1 pair diff).mpr inJ
  rcases r.clock.laminar _ (r.member hi.1) _ (r.member hj.1) _ inI common with sub|rev
  · have ne : i ≠ j := fun eq => out (eq.symm ▸ inJ)
    have h : j ∈ f.chain k (.wall i) :=
      mem_chain.mpr ⟨hj,sub,fun e => ne (Token.wall.inj e)⟩
    rw [show _ = ∅ from ui] at h
    exact notMem_empty _ h
  exact out (rev inJ)

end Dated
end GMP.Search.Cuts.Family
