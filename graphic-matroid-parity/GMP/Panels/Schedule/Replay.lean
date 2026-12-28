import GMP.Panels.Schedule.Begin
import GMP.Panels.Schedule.DirectApply

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u : ℕ} {y : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}
  {W : Finset (Node n m)}

open Sum GMP.Search.Names GMP.Shell.Meta
open scoped Classical

variable {J K : h.Peak} {p : h.Loose} {g : h.Group} {z : Fin n}

variable {v : h.Tile} {d : h.Draft} {q : Option (Node n m)}
variable {b c : Bool} {r w : Row n m}

open Face.Stair

variable {c₁ c₂ : h.Terminal} {p₁ p₂ : h.Plug} {C E : SignalSpace n m}

attribute [local irreducible] charts pack

open Commit

open Colors Dispatch Stack

namespace Numeric

variable {h} {ε : Bool} {S : Type} {D : Dispatch.Service S} (N : h.Numeric ε D)
  (P : h.Calendar)


open scoped symmDiff

variable {x y : Controller.State N.Moment} {ps : List (Traces (numRows n m))}

theorem replay (path : (N.driver P).arena.History x ps y) :
    y.1.bag.days = x.1.bag.days + ps.length ∧
      (N.driver P).arena.applied x.1.bag.interim ps = y.1.bag.interim := by
  induction path with
  | nil => exact ⟨rfl,rfl⟩
  | @cons x y z q ps step _ ih =>
    obtain ⟨_,_,Z,Y,paired,eq,f⟩ : N.turn x.1 q y.1 := step
    have gain : y.1.bag.days = x.1.bag.days+1 := by rw [f]; rfl
    refine ⟨by rw [List.length_cons,ih.1,gain]; omega,?_⟩
    change (N.driver P).arena.applied (applyPath h.pack.1.2.1 x.1.bag.interim q) ps = _
    rw [eq,x.1.bag.played Y paired,← f]
    exact ih.2

theorem replay_first {u : N.Moment} {V : Finset ℕ}
    (path : (N.driver P).arena.History (N.first,allot n m) ps (u,V)) :
    u.bag.days = ps.length ∧
      (N.driver P).arena.applied (GMP.mask s) ps = u.bag.interim := by
  obtain ⟨days,mask⟩ := N.replay P path
  change u.bag.days = 0 + ps.length at days
  rw [Nat.zero_add] at days
  have empty : N.first.bag.interim = GMP.mask s := by
    change GMP.mask (s ∆ (h.emptyBag.proposal ∩ h.loose)) = GMP.mask s
    rw [h.empty_proposal,empty_inter]
    exact congrArg GMP.mask (symmDiff_bot s)
  rw [← empty]
  exact ⟨days,mask⟩

end Numeric

end GMP.Panels.FrozenChart
