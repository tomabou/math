import GMP.Time.Search.NewCuts
import GMP.Time.Search.Miss

/-!
# The positive cuts are unchanged during the successful round

An old cut with an old parent retains the same gap. An old cut
acquiring a new parent was previously a root and that parent is
dated today. All newly created cuts have zero gap.
-/

namespace GMP.Search.FinalRound.Extension

open GMP.Graphic UMP.HI Names Ordered.Input Change

variable {n m k : ℕ} {c : Config (Node n m)} {u t : State (Node n m) Bit}
    {H K : Finset (Node n m)}

def Timed (c : Config (Node n m)) (t : State (Node n m) Bit) (k : ℕ) :=
  (c.frozen t k).Clock (c.view t).time

theorem at_top (clock : Timed c t k) (m : H ∈ t.cuts) (top : (c.frozen t k).Top H) :
    (c.frozen t k).weight H = (k : ℤ) - t.tick H := by
  have gap := (clock.top _ m top).2
  change 2*(t.tick H : ℤ)+1 = 2*(k : ℤ)+1 - 2*(c.frozen t k).weight H at gap
  omega

theorem under_parent (clock : Timed c t k) (m : H ∈ t.cuts) (p : K ∈ t.cuts)
    (edge : (c.frozen t k).Parent H K) :
    (c.frozen t k).weight H = (t.tick K : ℤ) - t.tick H := by
  have gap := (clock.parent _ m _ p edge).2
  change 2*(t.tick H : ℤ)+1 = 2*(t.tick K : ℤ)+1 - 2*(c.frozen t k).weight H at gap
  omega

variable (e : Extension u t k) (past : Covered u) (old : Timed c u k) (new : Timed c t k)
include e past new

theorem zero (m : H ∈ t.cuts) (fresh : H ∉ u.cuts) :
    (c.frozen t k).weight H = 0 := by
  have time := (e.fresh _ m fresh).1
  rcases new.laminar.top_or_parent (new.inhabited H m) with top|⟨K,p,edge⟩
  · rw [at_top new m top,time,sub_self]
  have away : K ∉ u.cuts := fun mem => fresh (e.nested past m mem edge.1.1)
  rw [under_parent new m p edge,time,(e.fresh _ p away).1,sub_self]

include old

theorem equal (mem : H ∈ u.cuts) :
    (c.frozen t k).weight H = (c.frozen u k).weight H := by
  obtain ⟨m,time⟩ := e.old H mem
  rcases new.laminar.top_or_parent (new.inhabited H m) with top|⟨K,p,edge⟩
  · have oldTop : (c.frozen u k).Top H :=
      fun V h sub => top V (e.old _ h).1 sub
    rw [at_top new m top,at_top old mem oldTop,time]
  rw [under_parent new m p edge,time]
  by_cases prev : K ∈ u.cuts
  · have oldEdge : (c.frozen u k).Parent H K :=
      ⟨edge.1,fun V h sub => edge.2 V (e.old _ h).1 sub⟩
    rw [(e.old _ prev).2,under_parent old mem prev oldEdge]
  have oldTop : (c.frozen u k).Top H := by
    intro V h sub
    by_contra ne
    have inc := edge.2 V (e.old _ h).1 (Finset.ssubset_iff_subset_ne.mpr ⟨sub,ne⟩)
    exact prev (e.nested past p h inc)
  rw [(e.fresh _ p prev).1,at_top old mem oldTop]

theorem positive : (c.frozen t k).positivePart.cuts = (c.frozen u k).positivePart.cuts := by
  ext H
  rw [UMP.Frozen.Chart.positivePart,UMP.Frozen.Chart.positivePart,
    Finset.mem_filter,Finset.mem_filter]
  by_cases mem : H ∈ u.cuts
  · rw [e.equal past old new mem]
    exact and_congr (iff_of_true (e.old _ mem).1 mem) Iff.rfl
  refine iff_of_false ?_ (fun h => mem h.1)
  intro h
  have zero := e.zero past new h.1 mem
  have pos := h.2
  omega

end GMP.Search.FinalRound.Extension
