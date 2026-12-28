import GMP.Correction.Bulletin
import GMP.Correction.History
import GMP.Correction.Separation

/-! # The printed boundaries suffice for the changes since a stored tour -/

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


namespace Printer
variable {h} (E₀ : h.Printer)

theorem small (lib : Valid h L) (on : B.sense false r) (level : h.rank r = d+1) :
    Anchor.Within 2 (E₀.codes d r) (Tour.room n m) := by
  have pos : 0 < h.rank r := by omega
  have left : B.Admitted false (h.upperPort (h.realToken r)) :=
    B.admit_socket (e := h.realToken r) (h.real_row r) on false (fun _ => pos)
  have side := h.upper_age (r := (h.realToken r).row) (by rw [h.real_row]; exact pos)
    (h.realToken r).actual
  have unit : B.Carries (Cords.sign (decide ((d+1)%2 = 0),E₀.print false r))
      (h.stencil (h.upperPort (h.realToken r))) := by
    refine B.as_pair (E₀.shown false _ (B.known on) (fun _ => pos)) ?_
    intro z nz
    rw [← left.lifted_stencil lib] at nz
    change h.age (h.upperPort (h.realToken r)) + h.rank (h.realToken r).row = 2*k+2 at side
    rw [h.real_row] at side
    rw [show (d+1)%2 = h.age (h.upperPort (h.realToken r))%2 by omega]
    exact B.lifted_side lib left.unused nz
  exact Cords.four_inside unit.bound

def axes (h : FrozenChart G s t k a) (S : Plugs.Store) (pos : ℕ → ℕ) (r : Row n m) :=
  (Anchor.tokens 2 (Bag.body h S true r)).map pos

theorem opens (flight : T.Travels ε B ℓ) (lib : Valid h L)
    (stored : Materialized (k,L,h.pack.1.1) S)
    (old : i ≤ ℓ.time) (simple : (T.spot i).SimpleAt ε) (bound : d < k+1)
    (lc : lane < N) (idx : Thresholds.level n lane = d) :
    (T.spot i).Drift B ε d (Thresholds.cuts N (k+1) (ℓ,E₀.pages T) i)
      lane limit (axes h S (ℓ.pos i)) := by
  apply flight.whole bound old
  intro j lo hj β
  obtain ⟨Y,eq⟩ := flight.step j hj
  let pick := rowOf (T.rows j) β (d+1)
  obtain ⟨l,lev⟩ := Y.row β (i := d+1) bound
  have on : (T.spot i).sense ε pick := flight.live lo hj.le l
  refine ⟨(Anchor.tokens 2 (E₀.codes d pick)).map (ℓ.pos i),?_,?_⟩
  · intro x hx
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hx
    have sz := E₀.small lib (simple.relax on) lev
    refine ⟨lc,idx.symm ▸ bound,j,lo,hj,q,?_,ite_eq_left (sz _ hq)⟩
    change q ∈ Anchor.tokens 3 (E₀.pages T j (Thresholds.level n lane))
    rw [idx]
    exact E₀.mem β hq
  intro w hw
  have pres : (T.spot i).ordinary ε d w :=
    ⟨flight.live (Nat.le_succ_of_le lo) hj hw.1,hw.2⟩
  have far : h.Apart pick w := by
    rw [eq] at hw
    exact (T.spot j).apart_target Y β ⟨d,bound⟩ hw
  have sign := E₀.shown false _ ((T.spot j).known l) (fun _ => by omega)
  exact (T.spot i).physical_contact simple lib stored (flight.tours old)
    (e₀ := h.realToken pick) (by rw [h.real_row]; exact on)
    (by rw [h.real_row]; exact lev) sign pres (by rw [h.real_row]; exact far)

end Printer
end GMP.Panels.FrozenChart
