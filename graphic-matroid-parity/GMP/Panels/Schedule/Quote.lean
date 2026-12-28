import GMP.Panels.Schedule.Begin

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


/-- No successful batch can toggle more direct and terminal labels
than there are original pairs. -/
def countCap (m k cap : ℕ) := min cap (m/(2*k+1))

theorem counted (B : h.Bag) {cap : ℕ} (le : B.days ≤ cap) :
    B.days ≤ countCap m k cap := by
  apply le_min le
  rw [Nat.le_div_iff_mul_le (by omega : 0 < 2*k+1),← B.length]
  simpa using card_le_univ B.proposal

/-- A bound in terms of individual scalar access costs, the
potential of the numerical service at initialization, and the cap.
The setup of that numerical service is accounted for separately. -/
def estimate (n m k cap entryPrice movePrice tariff price credit : ℕ) : ℕ :=
  let rows := numRows n m
  1300*rows + 174 +
  (4*entryPrice+68)*rows + credit + 5*(rows*rows.log2) + (price+9)*rows +
    tariff*(4*rows) + 9 + 3*(k+2) + (tariff+35)*numRecords n m +
    (tariff*(k+1) + movePrice + 443*(k+2) + 4 + 2*entryPrice*(k+1)*(k+1))*countCap m k cap +
    (26+14*m+64*GMP.Tree.capacity n m) + 4

noncomputable def quote (w : S) (cap : ℕ) :=
  estimate n m k cap N.entryPrice N.movePrice N.tariff N.base.price
    (N.base.credit (h.atStart ε) w)

end Numeric

end GMP.Panels.FrozenChart

