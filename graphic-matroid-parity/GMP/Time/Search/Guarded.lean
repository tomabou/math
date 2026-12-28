import GMP.Time.Search.Update
import GMP.Time.Search.Semantic

/-!
# Complete scalar mutation at the first live slot

The output, its revised data structures, and its price all come
from the same program execution. The proof never assumes a plan,
a label order, or a common ancestor as an additional input.
-/

namespace GMP.Search.Change.Core.Ready

open GMP.Cost GMP.Graphic UMP.HI Names Ordered.Input Climb Ordered

variable {n m k h i j : ℕ} {x y : Node n m} {t : State (Node n m) Bit}
  {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {fn : Node n m → Physical.Code (Node n m)} {q : Core}

variable (a : q.Ready G s t fn) (hs : UMP.Independent G.matrix s)
include a hs

theorem grow (r : (machine G.matrix s).Ready (valid G.matrix s) k t)
    (first : (lowerGrid G.matrix s k).First t (growKey i j)) :
    Effect G s t k fn q ((lowerGrid G.matrix s k).act (growKey i j) t)
      (growRun ((k,q),i,j)) := by
  obtain ⟨x,y,p,v,u,hit⟩ := first.1
  have e := discovery_eq (i := i) (j := j) p v u hit
  have after := (grow_law (law hs) k).advance r first e
  have args := a.growArgs_val (i := i) (j := j) hs p v u hit
  have issue := issue_lower r.good (a.discover p v u hit) (both G.matrix s t x y)
    a.workspace q.guide q.stamps
  rw [e]
  exact growRun_effect args (a.write hs after.1.good issue)

theorem join (r : (machine G.matrix s).Grown (valid G.matrix s) k t)
    (first : (upperGrid G.matrix s k).First t (joinKey h i j)) :
    Effect G s t k fn q ((upperGrid G.matrix s k).act (joinKey h i j) t)
      (joinRun ((k,q),h,i,j)) := by
  obtain ⟨_,_,_,x,y,p,v,hit,sep⟩ := first.1
  have e := inspection_eq (h := h) (i := i) (j := j) p v hit sep
  have args := a.joinArgs_val (h := h) (i := i) (j := j) p v
  cases same : (machine G.matrix s).sameRoot t x y with
  | false =>
    rw [same] at args
    rw [e,same,ite_eq_right (by simp)]
    exact joinRun_stop _ _ _ args
  | true =>
    rw [same] at args
    rw [same,ite_eq_left rfl] at e
    have after := (join_law (law hs) k).advance r first e
    have scan := merge_at r first p v hit sep same
    obtain ⟨f,found⟩ := fork_at scan
    have issue := issue_upper r.good scan found a.directory.group.slots.loc
      a.directory.group.guide.models a.workspace
    rw [e]
    exact joinRun_effect args (a.write hs after.1.good issue)

end GMP.Search.Change.Core.Ready
