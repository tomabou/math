import GMP.Panels.Schedule.Quote
import GMP.Panels.Schedule.KernelSteps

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


theorem affordable (w : S) {B : h.Bag} {cap setup price last : ℕ}
    (lim : B.days ≤ cap)
    (start : setup + bills h.lists (h.folder ε h.blankLedger) P.scheme
        GMP.Panels.Cuts.Setup.initial (allot n m) ≤ 1300*numRows n m + 174)
    (during : price ≤ (N.driver P).charges N.first (allot n m)
      (h.folder ε h.blankLedger) (h.atStart ε) w h.tests.size B.days)
    (finish : last ≤ 26+14*m+64*GMP.Tree.capacity n m) :
    Kernel.bill setup price last ≤ N.quote w cap := by
  have calls := Nat.mul_le_mul_left (N.tariff+35) h.tests_length
  have hits := Nat.mul_le_mul_left
    (N.tariff*(k+1) + N.movePrice + 443*(k+2) + 4 + 2*N.entryPrice*(k+1)*(k+1)) (counted B lim)
  change price ≤
    bills h.lists (h.folder ε h.blankLedger) P.scheme
        GMP.Panels.Cuts.Setup.initial (allot n m) +
      (4*N.entryPrice+68)*numRows n m + N.base.credit (h.atStart ε) w +
      5*(numRows n m*(numRows n m).log2) + (N.base.price+9)*numRows n m +
      N.tariff*(4*numRows n m) + 9 + 3*(k+2) + (N.tariff+35)*h.tests.size +
      (N.tariff*(k+1) + N.movePrice + 443*(k+2) + 4 + 2*N.entryPrice*(k+1)*(k+1))*B.days at during
  unfold Kernel.bill quote estimate
  dsimp only
  omega

end Numeric

end GMP.Panels.FrozenChart
