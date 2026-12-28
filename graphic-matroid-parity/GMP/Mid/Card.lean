import GMP.Correction.Feedback
import GMP.Thresholds.Issued
import GMP.Inspect.Date
import GMP.Evolution.Scalar

/-! # A consultation on a fixed pair of copies -/

namespace GMP.Records

open GMP.Cost GMP.Queries GMP.Panels

def headerView (E : Type) : (Thresholds.Book × E) × Tables → Thresholds.Book :=
  fun x => x.1.1

theorem header_ok (E : Type) : View Bit (headerView E) := .fst (.fst .arg)

structure TwoName (E : Type) where
  fee : Fees
  engine : Thresholds.Engine (fee.bus (Thresholds.Book × E)) (header_ok E)

theorem twoName (E : Type) : Nonempty (TwoName E) := by
  obtain ⟨fee⟩ := fees
  obtain ⟨engine⟩ := Thresholds.compile (fee.bus _) (header_ok E)
  exact ⟨fee,engine⟩

namespace TwoName

variable {E : Type} (cpu : TwoName E) (send : Editor (Thresholds.Book × E))

def control (step : Posts.Step cpu.engine.sys) : Posts.Control cpu.engine.sys :=
  ⟨lift _ (decode 1),lift _ (computed routeCode),step⟩

def driver := cpu.control (Posts.write cpu.engine.sys (writer send))
def dispatch := (cpu.driver send).service Tracks.blank Tracks.badge_scalar

def atRank (s : Posts.State cpu.engine.sys) := Tour.History.current s.2.2.2.2.2.2.2

theorem atRank_checked : Tour.RankReader Bit cpu.atRank :=
  Tour.History.checkedCurrent.right.right.right.right.right.right.right

end TwoName
end GMP.Records

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u f : ℕ} {y z : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}

open Sum
open scoped Classical Matrix

variable {J K : h.Peak}

open GMP.Trail GMP.Search.Names
variable {L : Library} {a₁ b₁ : Node n m} {r w : Row n m} {d : ℕ}

open Commit

open GMP.Plugs
variable {c₁ c₂ : h.Terminal} {v : h.Tile} {v₀ : h.Draft}
  {b : Bool} {z₀ : Fin n} {p₁ p₂ : Units} {S : Plugs.Store}

open GMP.Shell.Meta GMP.Cost Plugs

variable {W : Type} {get : Plugs.Get W} {w₀ : W}
  {R : Array Tree.Row} {P : Tour.Points} {rot : ℕ → ℕ} {X : Array ℕ} {c c₁' c₂' : ℕ}
  {o : Flag n m}

open GMP.Contact
variable {v₁ v₂ : Mark} {B : h.Bag} {g' : h.Group}

variable {r₁ r₂ r₃ : Row n m} {ε : Bool} {D₁ : Front (Row n m)}
attribute [local irreducible] pack

open Face.Stair GMP.Refresh GMP.Rays
variable {g : h.Group} {C E : SignalSpace n m} {rank : ℕ → ℕ}

open GMP.Cords GMP.Queries
open GMP.Queries.Tracks (Pairs)
variable {α β : Ticket} {u₁ u₂ : Couple}


open GMP.Queries.Channels
open GMP.Queries.Anchor (Cuts)
variable {Z : Commit.Positions (Row n m)} {B' : h.Bag} {ℓ ℓ' : Tracks.Ledger G}

open GMP.Queries.Anchor (tokens Within)
open GMP.Queries.Thresholds (Journal)
variable {T T' : h.Itinerary} {lane limit : ℕ} {N : ℕ} {d₀ : Fin (k+1)}
  {j₀ : Fin 2}

variable {aux : Type} {env : Records.Desk aux} {slot : Tracks.Badge}
  {array : Posts.ArrayOf Tracks.Badge} {ids : Array ℕ} {data : Tour.History.Data}
  {sel : ℕ} {ban : Classes.Ban} {p : ℕ} {tab : Classes.Table Tracks.Badge}
open GMP.Queries.Thresholds (Batch Date)

variable {cpu : Records.TwoName aux}
  {send : Records.Editor (Thresholds.Book × aux)}
  {step : Posts.Step cpu.engine.sys}


structure Printed (S : Plugs.Store) (a : Posts.ArrayOf Tracks.Badge) : Prop where
  size : a.size = numRows n m
  tags : Bag.ListedRows h S (Classes.table Tracks.blank a)

namespace Printed
variable {h}

theorem range (print : h.Printed S array) (pos : 0 < k)
    (lib : Valid h L) (stored : Materialized (k,L,h.pack.1.1) S)
    (p : ℕ) (B : h.Bag) (ε : Bool) :
    Thresholds.InRange n m k p
      (Tracks.all (Tracks.span n) (Classes.table Tracks.blank array) (B.view ε).initial) := by
  rintro z ⟨x,yes,sitting,j,hj,idx⟩
  have on : B.sense ε x := ((B.view ε).keeps x).mp yes
  have slot := print.tags.slot sitting
  rw [print.tags.tags x] at idx
  refine ⟨?_,?_,?_⟩
  · rw [idx]
    exact Tracks.lane (m := m) (h.port_range pos x) hj
  · rw [slot]
    change h.crest x + 1 < numRows n m + 2
    have := h.crest_limit (B.known on)
    omega
  rw [slot]
  exact h.emptyBag.body_fits lib stored ((h.empty_live false x).mpr (B.known on)) true (by simp)

end Printed
end GMP.Panels.FrozenChart
