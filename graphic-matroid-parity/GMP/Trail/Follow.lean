import GMP.Trail.Names

/-!
# Following the actual code paths
-/

namespace GMP.Trail

open GMP.Search GMP.Search.Ordered.Input GMP.Search.Names GMP.Panels GMP.Panels.Ancestry
open UMP.HI

variable {n m k j f : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {L : Library}
  {i x y u w : Node n m} {l : List (Node n m × Node n m)}

def ids (l : List (Node n m × Node n m)) := l.map (fun a => num a.1)

def position (L : Library) (j : ℕ) := (slot L.2.2.1 j).1

namespace Valid

theorem label (ok : Valid h L) (first : (h.code x).1 = some i) :
    position L (num i) = num x := congrArg Prod.fst (ok.get first)

theorem sentinel (ok : Valid h L) : position L 0 = 0 :=
  congrArg Prod.fst ok.stored.empty

theorem follows (ok : Valid h L) (walk : Walk h.code i l) :
    Follows L.2 (num i) (ids l) := by
  induction walk with
  | @last i x code =>
    have first : (h.code x).1 = some i := congrArg Prod.fst code
    have next : link L.2.2.1 (num i) = 0 := by rw [link,ok.get first,code]; rfl
    refine Track.more (positive _) (by rw [ok.size]; exact bound _) ?_
    rw [next]
    exact Track.stop ((positive i).trans (ok.size.symm ▸ bound i))
  | @step i j x code l _ ih =>
    have first : (h.code x).1 = some i := congrArg Prod.fst code
    have next : link L.2.2.1 (num i) = num j := by rw [link,ok.get first,code]; rfl
    refine Track.more (positive _) (by rw [ok.size]; exact bound _) ?_
    rw [next]
    exact ih

theorem length (ok : Valid h L) (walk : Walk h.code i l) :
    (ids l).length ≤ L.2.2.1.size := by
  rw [ids,List.length_map,ok.size,Tree.capacity]
  have le := walk.linear (h.codeForest ok.lineage)
  rw [Names.width] at le
  omega

theorem path (ok : Valid h L) (walk : Walk h.code i l) : h.pathMark i = Walk.indicator l := by
  apply h.path_value ok.lineage
  have forest := h.codeForest ok.lineage
  refine ⟨funext (walk.recover forest),?_⟩
  intro x live
  apply walk.active forest
  by_contra ne
  exact live (ite_eq_right ne)

theorem path_iff (ok : Valid h L) (walk : Walk h.code i l) (x : Node n m) :
    h.pathMark i x ≠ 0 ↔ x ∈ l.map Prod.snd := by
  rw [ok.path walk]
  unfold Walk.indicator
  split
  · exact iff_of_true one_ne_zero ‹_›
  exact iff_of_false (not_not.mpr rfl) ‹_›

theorem real (ok : Valid h L) (live : (config G.matrix s).real i = true) :
    ∃ l, Walk h.code i l := Walk.exists_of (h.codeForest ok.lineage) live

theorem output (ok : Valid h L) (walk : Walk h.code i l) {q : Window}
    (eq : position L (reaches L.2 q (num i)) = num x) : x ∈ l.map Prod.snd := by
  rcases within ok.ready (ok.follows walk) q with e|m
  · rw [e,ok.sentinel] at eq
    exact ((positive x).ne eq).elim
  obtain ⟨⟨j,y⟩,m,u⟩ := List.mem_map.mp m
  rw [← u,ok.label (walk.item m)] at eq
  exact List.mem_map.mpr ⟨_,m,Names.injective eq⟩

end Valid
end GMP.Trail
