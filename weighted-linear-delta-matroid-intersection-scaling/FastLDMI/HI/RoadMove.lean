import FastLDMI.HI.Road

/-!
# Moving routes through insertions and relabelings

A route is transported one old block at a time. Its entrance may change
parent. At all other separators, the order of low neighbors is preserved.
A row whose entries change outside the block already had a neighbor there.
This last condition also covers the immediate retirement exception.
-/
namespace FastLDMI.HI
open LDMI Finset
variable {U K : Type} [DecidableEq U] [Field K]
    {A B : Mat U K} {r q : U → ℕ} {pre post : U → U → Prop}
    {a b c e f x y i j u v : U} {S T L M P Q C : Finset U}

structure Shift (A : Mat U K) (r : U → ℕ) (pre : U → U → Prop)
    (B : Mat U K) (q : U → ℕ) (post : U → U → Prop) (C : Finset U) : Prop where
  inner : ∀ i ∈ C, ∀ j ∈ C, A i j = B i j
  exterior : ∀ i ∈ C, ∀ j ∉ C, Edge B i j → ∃ k ∉ C, Edge A i k
  order : ∀ i ∈ C, ∀ j ∈ C, q i ≤ q j ↔ r i ≤ r j
  retained : ∀ a ∈ C, ∀ e ∈ C, pre a e → post a e
  earlier : ∀ a ∈ C, ∀ e ∈ C, pre a e → ∀ i ∈ C, ∀ j,
    Edge B j i → q j ≤ q a → Edge A j i ∧ r j ≤ r a

namespace Shift
variable (h : Shift A r pre B q post C)
include h

theorem outside (s : S ⊆ C) (hi : i ∈ S) (hj : j ∉ S) (edge : Edge B i j) :
    ∃ k ∉ S, Edge A i k := by
  by_cases l : j ∈ C
  · exact ⟨j,hj,by rwa [Edge,h.inner _ (s hi) _ l]⟩
  obtain ⟨k,n,e⟩ := h.exterior _ (s hi) _ l edge
  exact ⟨k,mt (@s _) n,e⟩

theorem piece (s : S ⊆ C) (w : Piece A r x S) : Piece B q x S := by
  refine ⟨w.last,w.inner.congr ?_,?_⟩
  · exact fun i hi j hj =>
      h.inner i (s (mem_of_mem_erase hi)) j (s (mem_of_mem_erase hj))
  intro i hi j hj hit
  obtain ⟨k,n,e⟩ := h.outside s hi hj hit
  exact (h.order _ (s hi) _ (s w.last)).mpr (w.limit _ hi _ n e)

omit [DecidableEq U] in
theorem gate (s : S ⊆ C) (ha : a ∈ C) (par : pre a e) (g : Gate A r a e S) :
    Gate B q a e S := by
  have hit : ∀ i ∈ S, ∀ j, Edge B j i → q j ≤ q a → j = a ∧ i = e := by
    intro i hi j e' le
    obtain ⟨ed,l⟩ := h.earlier _ ha _ (s g.entrance) par _ (s hi) _ e' le
    exact g.exactHit i hi j ed l
  refine ⟨g.entrance,by rw [Edge,← h.inner _ ha _ (s g.entrance)]; exact g.edge,?_,hit⟩
  intro i hi j edge
  by_contra! lt
  exact lt.ne (congrArg q (hit _ hi _ edge lt.le).1)

theorem road (s : S.erase e ⊆ C)
    (base : Gate B q b e S) (first : post b e)
    (advance : ∀ i ∈ S.erase e, r a < r i → q b < q i)
    (path : Road A r pre a e x S) : Road B q post b e x S := by
  induction path generalizing b with
  | last w => exact .last ⟨base,advance _ w.body.last w.step,h.piece s w.body,first⟩
  | @more a e x f y S T w tail d ih =>
    have ne := disjoint_left.mp d w.gate.entrance
    have l : S.erase e ⊆ (S ∪ T).erase e := by grind
    have t : T ⊆ (S ∪ T).erase e := by grind
    have sx := s (l w.body.last)
    have st := t.trans s
    have next := h.gate st sx tail.parent tail.gate
    have ent : Gate B q b e S := ⟨w.gate.entrance,base.edge,
      fun _ hi => base.limit _ (mem_union_left _ hi),
      fun _ hi => base.exactHit _ (mem_union_left _ hi)⟩
    refine .more ⟨ent,advance _ (l w.body.last) w.step,h.piece (l.trans s) w.body,first⟩
      (ih ((erase_subset ..).trans st) next
        (h.retained _ sx _ (st tail.gate.entrance) tail.parent) ?_) d
    intro i hi lt
    exact lt_of_not_ge (mt (h.order _ (st (mem_of_mem_erase hi)) _ sx).mp lt.not_ge)

end Shift
end FastLDMI.HI
