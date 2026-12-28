import GMP.Panels.Schedule.Supply
import GMP.Panels.Schedule.Close
import GMP.Panels.Schedule.Replay
import GMP.Panels.Schedule.Charge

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

variable {cap setup : ℕ} {z : GMP.Cost.Run (Stack.Result (Aux × S))}
  {xs : Traces (numRows n m)}

theorem projected (q : Kernel.Decoder) {L : Ledger} {buf : Buffer} {u : Timing}
    {bits : Array Bool} {desk : Desk S} {labels : Labels} {b : Mask} {days : ℕ}
    (r : z.1 = ((work buf (h.folder ε L) u (h.book bits) desk,labels,b),days))
    (cap : ℕ) : Kernel.decodeWith q (h.assets cap) z.1 = q ((a.positions,L),a.gates,b) := by
  rw [r]
  rfl

theorem decoded (w : S)
    (start : setup + bills h.lists (h.folder ε h.blankLedger) P.scheme
        GMP.Panels.Cuts.Setup.initial (allot n m) ≤ 1300*numRows n m + 174)
    (len : xs.length = h.tests.size)
    (all : ∀ r u, (r,u) ∈ xs ↔ h.central r u)
    (done : (N.driver P).Completed N.first (allot n m) (h.folder ε h.blankLedger)
      (h.atStart ε) w xs cap (GMP.mask s) z) :
    let final := Kernel.decode (h.assets cap) z.1
    h.Gives ε cap (final.1,decide (z.1.2 = cap)) ∧
      Kernel.bill setup z.2 final.2 ≤ N.quote w cap := by
  obtain ⟨y,V,v,buf,j,t',c,w',ps,ready,history,result,le,stop,cost⟩ := done
  have good : N.OK y := ready.good
  obtain ⟨L,bits,rfl,rfl,file,_⟩ := ready.layout
  obtain ⟨days,mask⟩ := N.replay_first P history
  rw [mask,← days] at result
  have last : Kernel.decode (h.assets cap) z.1 =
      GMP.Shell.Close.run ((a.positions,L),a.gates,y.bag.interim) :=
    projected GMP.Shell.Close.run result cap
  obtain ⟨exactMask,price⟩ := file.result
  have finish : (Kernel.decode (h.assets cap) z.1).1 = GMP.mask (s ∆ y.bag.proposal) :=
    (congrArg Prod.fst last).trans exactMask
  rw [← days] at le stop cost
  rw [len] at cost
  refine ⟨⟨y.bag,good.bound,le,fun e => N.finish_all P all (stop e),?_⟩,
    N.affordable P w le start ((Nat.le_add_right _ _).trans cost)
      ((congrArg Prod.snd last).trans_le price)⟩
  rw [finish,result]

end Numeric

end GMP.Panels.FrozenChart
