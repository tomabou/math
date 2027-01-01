import FastLDMI.Window.Work.List

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open DTree Arms.Dag MM Blocking.Emit Star Scan
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {κ : ℕ}
  {i j h : V} {l w : List V} {n k : ℕ} {q : V → ℤ} {c : ℤ}
  {s t : State V K} {D : Data V K} {M : Model D} {p : Keys V}
  {a b : Option V} {P R : Finset V} {e : Bank V K}

/-!
# Storage for the restricted scan

Tags are looked up through the original hub. Waking a star changes
one owner. The first-contact table is material on active group names
and on the permitted dormant axes. Every other entry is unused.
-/

structure Desk (V K : Type) where
  owner : V → Option V
  kind : V → Kind
  stamp : V → ℕ
  side : V → Option V
  coeff : V → K
  memo : V → Option (Option V)
  last : ℕ
  tape : Tape V

namespace Desk

def tag (d : Desk V K) (m : V → V) (i : V) := leader d.owner (m i)
def source (d : Desk V K) (i : V) := leader d.side i
def mode (d : Desk V K) (m : V → V) (i : V) := d.kind (d.tag m i)
def rank (d : Desk V K) : Option V → ℕ
  | none => 1
  | some i => d.stamp i

def first (d : Desk V K) (m : V → V) (i : V) := (d.memo (d.tag m i)).getD none
def born (d : Desk V K) (m : V → V) (i : V) := d.rank (d.first m i)

def record (s : State V K) (i : V) := if s.seen i then some (s.first i) else none

structure Cache (g : V → Option (Option V)) (s : State V K) (R : Finset V) : Prop where
  sleep : ∀ i ∈ R, s.mode i = .off → g i = record s i
  active : ∀ i, s.active i → g (s.tag i) = some (s.parent i)

structure Plays (d : Desk V K) (D : Data V K) (s : State V K) (R : Finset V) (p : Keys V) : Prop where
  owner : ∀ i, d.tag D.hub i = s.tag i
  kind : d.kind = s.kind
  stamp : d.stamp = s.stamp
  side : d.source = s.side
  coeff : d.coeff = s.coeff
  memo : Cache d.memo s R
  last : d.last = s.last
  tape : d.tape.Correct p s

end Desk

end
end FastLDMI.Gliding
