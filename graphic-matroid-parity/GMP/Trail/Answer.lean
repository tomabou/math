import GMP.Trail.Mark

/-!
# Correctness of the membership query
-/

namespace GMP.Trail

open GMP.Search GMP.Search.Ordered.Input GMP.Search.Names GMP.Panels GMP.Panels.Ancestry
open UMP.HI

variable {n m k j f : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {L : Library}
  {i x y u w : Node n m} {l : List (Node n m × Node n m)}

theorem Valid.answer (ok : Valid h L) (live : (config G.matrix s).real i = true)
    (x : Node n m) : (mark (L,num i,num x)).1 = (L,h.pathMark i x) := by
  obtain ⟨l,walk⟩ := ok.real live
  rw [mark_eq,ok.path walk,Trail.answer,Walk.indicator]
  by_cases m : x ∈ l.map Prod.snd
  · obtain ⟨⟨r,y⟩,mem,eq⟩ := List.mem_map.mp m
    change y = x at eq
    subst y
    have first := walk.item mem
    have dep : boundDepth (L,num x) = depth (tally L.2 (num r)) := by
      rw [boundDepth,ok.codes,Probe.encode,first]
      rfl
    have found := hit ok.ready (ok.follows walk) (ok.length walk)
      (show num r ∈ ids l from List.mem_map.mpr ⟨_,mem,rfl⟩)
    rw [dep,found,ok.label first,ite_eq_left rfl,ite_eq_left m]
  rw [ite_eq_right (fun e => m (ok.output walk e)),ite_eq_right m]

end GMP.Trail
