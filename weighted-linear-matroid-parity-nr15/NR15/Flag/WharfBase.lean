import NR15.Flag.ZoneStamp
import NR15.Flag.ShelfPaid
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Wharf
open NR53 NR53.Phys NR53.Phys.Bands NR15.Run Finset NR15.Tier NR15.Root.DNS Numerical
open NR15.Flag.Ordered NR15.Flag.Ordered.Bottom
open scoped Classical
variable {F X : Type} [Field F] [DecidableEq F] {ι : Type} {T : ι → ℝ}

/-- Raw permutation, birth base, centre hub, and previous pin (zero for a head). -/
abbrev Route := Epoch.Codes × ℕ × ℕ × ℕ
abbrev Form (F : Type) := Bottom.Station F × Route

def N (u : Route) := u.1.1
def base (u : Route) := u.2.1
def center (u : Route) := u.2.2.1
def last (u : Route) := u.2.2.2
def pin (u : Route) := Zone.mark (N u) (base u)
def beginAt (u : Route) := Zone.openAt (N u) (base u)
def hub (u : Route) (i : ℕ) :=
  if i = center u ∧ last u ≠ 0 then last u else base u + Epoch.raw u.1 i
def dup (u : Route) (i : ℕ) := i = center u ∧ last u = 0
def copy (u : Route) (j : ℕ) := Zone.start (N u) (base u)+j
def live (u : Form F) (i j : ℕ) :=
  if lowerAt u.1.1 i = 0 then Epoch.raw u.2.1 ((cardAt u.1 i).2 j)
  else Bundle.name (prior u.1 i) j
def arm (u : Form F) (i j : ℕ) :=
  if i = center u.2 ∧ last u.2 = 0 then copy u.2 j else live u i j
def packet (u : Form F) (i : ℕ) : Bundle.Packet :=
  ((sizeOfCard u.1 i,tab 0 (sizeOfCard u.1 i) (arm u i)),(prior u.1 i).2)
def item (u : Form F) (i : ℕ) : Deck.Entry :=
  ((hub u.2 i,(tipInfo u.1 i).2),packet u i)
def cargo (u : Form F) : Deck.Input :=
  (roster u.1,Stack.spread (roster u.1) starter (item u))
def target (u : Form F) := (Deck.row (cargo u) (center u.2)).2

theorem row {u : Form F} {i : ℕ} (v : i ∈ RangeCheck.support (roster u.1)) :
    Deck.row (cargo u) i = item u i := Stack.spread_on v

end NR15.Flag.Aux.Wharf
