import GMP.Press.Volume

/-! # A committed prefix of the two arrays -/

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

variable {a₀ b₀ q : ℕ} {L' : Library} {u : Plugs.Source W} {O : Press.Kit W}
  {E₀ : h.Printer} {books : Thresholds.Book} {out : Axis.Tape}
  {bits : Array Bool} {book : Commit.Book}
namespace Printer
variable {h}

structure Trace (E₀ : h.Printer) (T : h.Itinerary) (len : ℕ) (a : Axis.Tape) : Prop where
  size : a.size = len
  cell : ∀ j d, d < k+1 → j*(k+1)+d < len → a[j*(k+1)+d]? = some (E₀.printCell (T.rows j) d)

structure InPrint (E₀ : h.Printer) (T : h.Itinerary) (len : ℕ)
    (K : Thresholds.Book) (a : Axis.Tape) : Prop where
  physical : E₀.Trace T len a
  high : K.1.1 = k+1
  span : K.1.2 = 2*Tracks.span n
  size : K.2.size = len
  cell : ∀ j d, d < k+1 → j*(k+1)+d < len → K.2[j*(k+1)+d]? = some (E₀.pages T j d)

theorem atDate (dlt : d < k+1) :
    j*(k+1)+d < i*(k+1) ↔ j < i := by
  constructor
  · intro small
    by_contra! bad
    have := Nat.mul_le_mul_right (k+1) bad
    omega
  intro hj
  have := Nat.mul_le_mul_right (k+1) hj
  rw [Nat.succ_mul] at this
  omega

theorem InPrint.listed (ok : E₀.InPrint T (i*(k+1)) books out) :
    Thresholds.Listed n (k+1) i (E₀.pages T) books :=
  ⟨ok.high,ok.span,ok.size,fun j hj d hd => ok.cell j d hd ((atDate hd).mpr hj)⟩

theorem Trace.recorded (trace : E₀.Trace T (ℓ.time*(k+1)) out) (flight : T.Travels ε B ℓ) :
    T.Recorded ℓ.time out := by
  refine ⟨trace.size,?_⟩
  intro j hj d hd
  obtain ⟨Y,_⟩ := flight.step j hj
  rw [Axis.lookup,trace.cell _ _ hd ((atDate hd).mpr hj)]
  exact E₀.document Y hd

theorem beginning (trace : E₀.Trace T (i*(k+1)) out)
    (old : Thresholds.Listed n (k+1) i (E₀.pages T) books) :
    E₀.InPrint (T.arrive i Z B) (i*(k+1)) books out := by
  refine ⟨⟨trace.size,?_⟩,old.high,old.bits,old.length,?_⟩
  · intro j d hd lt
    have hj := (atDate hd).mp lt
    simp only [Itinerary.arrive,ite_eq_left hj]
    exact trace.cell _ _ hd lt
  intro j d hd lt
  have hj := (atDate hd).mp lt
  rw [old.cells _ hj _ hd,E₀.saved T i Z B j hj d hd]

end Printer
end GMP.Panels.FrozenChart
