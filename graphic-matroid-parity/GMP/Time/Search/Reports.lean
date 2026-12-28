import GMP.Time.Search.High
import GMP.Time.Search.Kruskal

/-!
# Linear output bounds for the two kinds of contact graph

Distinct directed reports can be charged to distinct arcs. In a small
graph old and new reports charge distinct joins in their respective
trees. These are counts before any global block tests.
-/

namespace GMP.Search

open Finset Position

namespace Network.High

variable {V : Type*} {D : Network V} {H : D.History} {stop : Turn}
  {L : Low H stop} (R : High L)

/-- A suitable arc can be chosen separately for each distinct report.
Its two register values fix the reported pair. -/
theorem candidate_count (S : Finset (Position × Position)) (arcs : Finset (V × V))
    (all : ∀ ⦃u v⦄, D.arc u v → (u,v) ∈ arcs)
    (emitted : ∀ p ∈ S, R.Candidate p.1 p.2) : S.card ≤ arcs.card := by
  classical
  let f (e : V × V) := (R.mark e.1,L.mark e.2)
  have map : (S.image (fun p => (some p.1,some p.2))) ⊆ arcs.image f := by
    intro a ha
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
    obtain ⟨u,v,e⟩ := emitted p hp
    exact mem_image.mpr ⟨(u,v),all e.arc,Prod.ext e.high e.low⟩
  have inj : Function.Injective (fun p : Position × Position => (some p.1,some p.2)) := by
    intro p q h
    exact Prod.ext (Option.some.inj (congrArg Prod.fst h))
      (Option.some.inj (congrArg Prod.snd h))
  have h := (card_le_card map).trans card_image_le
  rwa [card_image_of_injective _ inj] at h

end Network.High

namespace LocalGraph.Replay

variable {T U : MergeTree} {G : LocalGraph T} {C : G.Calendar} (P : Replay C U)

private theorem count_joins (U : MergeTree) (clock : ℕ → ℕ → ℕ)
    (uniq : ∀ ⦃x y a b⦄, G.edge x y → G.edge a b → clock x y = clock a b → x = a ∧ y = b)
    (S : Finset (ℕ × ℕ))
    (emitted : ∀ p ∈ S, G.edge p.1 p.2 ∧ U.Joined (clock p.1 p.2) p.1 p.2) :
    S.card + 1 ≤ U.count := by
  let dates := (U.cells 0).image Cell.date
  have le : S.card ≤ dates.card := by
    apply card_le_card_of_injOn (fun p => clock p.1 p.2 + 1)
    · intro p hp
      obtain ⟨v,hv,_,time⟩ := (emitted p hp).2
      exact mem_image.mpr ⟨v,hv,time⟩
    · intro p hp q hq h
      obtain ⟨a,b⟩ := uniq (emitted p hp).1 (emitted q hq).1 (Nat.add_right_cancel h)
      exact Prod.ext a b
  exact (Nat.add_le_add_right (le.trans card_image_le) 1).trans (U.cells_count 0)

/-- The two output classes charge at most k minus one edges each.
The bound also holds for a prefix ending in an early hit. -/
theorem candidate_count (S : Finset (ℕ × ℕ))
    (emitted : ∀ p ∈ S, P.Candidate p.1 p.2) : S.card + 2 ≤ 2 * T.count := by
  classical
  let old (p : ℕ × ℕ) := C.old p.1 p.2
  have oldCount : (S.filter old).card + 1 ≤ T.count := by
    apply count_joins T C.work (G := G) (fun _ _ _ _ => C.work_unique)
    intro p hp
    obtain ⟨mem,h⟩ := mem_filter.mp hp
    obtain ⟨edge,_,⟨_,joined⟩ | ⟨no,_⟩⟩ := emitted p mem
    · exact ⟨edge,joined⟩
    exact (no h).elim
  have newCount : (S.filter (fun p => ¬old p)).card + 1 ≤ T.count := by
    rw [← P.copies]
    apply count_joins U C.scan (G := G) (fun _ _ _ _ => C.scan_unique)
    intro p hp
    obtain ⟨mem,h⟩ := mem_filter.mp hp
    obtain ⟨edge,_,⟨yes,_⟩ | ⟨_,joined⟩⟩ := emitted p mem
    · exact (h yes).elim
    exact ⟨edge,joined⟩
  have := card_filter_add_card_filter_not (s := S) old
  omega

end LocalGraph.Replay
end GMP.Search
