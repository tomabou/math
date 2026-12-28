import GMP.Records.Read

/-!
# Exact point queries on a virtual row

Both numerical contacts in a comparison are reported even when
only one is searched for. A virtual query needs no realized slot.
-/

namespace GMP.Records

open GMP.Queries.Digit (Bit)
open GMP.Cost GMP.Near.Fixed GMP.Tour GMP.Reduction.ArrayCode
open GMP.Queries GMP.Cords
open GMP.Queries.Anchor (Tuple tokens)
open GMP.Queries.Tracks (Pairs)
open GMP.Panels.Dispatch (Request Keys)
open GMP.Plugs (Record)

variable {i j n m c d k L : ℕ} {p q : Pairs} {v : Tracks.Rays}
  {a b : Bool} {pos rot : ℕ → ℕ} {G : Instance (Fin n) (Fin m)}
  {E W X Y Z U V : Type} {reader : E → Digit} {f : Digit}

abbrev Tables := Array Tree.Row × Cords.Book

def vacant : Plugs.Cache := (((false,0),0,0),((false,0),0,0),0,0)

def order (z : Tables × ℕ × ℕ) :=
  Rays.arrange (z.1.2.1,(z.1.1,z.1.2.2.2,vacant),0,(false,z.2.1),false,z.2.2)

def orderCode : Formula Bit order :=
  Formula.focus (h := fun z : Tables × ℕ × ℕ =>
    (z.1.2.1,(z.1.1,z.1.2.2.2,vacant),0,(false,z.2.1),false,z.2.2))
    (by unfold vacant; certify_cost) Rays.orderCode

def entryCost (price : Rays.Charges) (c : ℕ) := 2*Rays.couplePrice price.arc c + price.finish + 4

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

variable {J K : h.Peak} {p : h.Loose}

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

namespace Bag

variable {h} (B : h.Bag)

open GMP.Cords GMP.Queries
open GMP.Queries.Tracks (Pairs)
variable {α β : Ticket} {u₁ u₂ : Couple} {l₁ : Tracks.Ledger G}
  {tab : Classes.Table Tracks.Badge} {sel : ℕ} {ban : Classes.Ban}

open GMP.Reduction.ArrayCode GMP.Records
variable {E₀ : Type} {reader : E₀ → Digit} {ρ : Digit} {e₀ : E₀} {c₀ : ℕ}

def cells (h : FrozenChart G s t k a) (S : Plugs.Store) (R : Array Tree.Row) : Records.Tables :=
  (R,listing h S)

theorem tell_virtual (lib : Valid h L) (stored : Materialized (k,L,h.pack.1.1) S)
    (l : B.sense ε r) (b : Bool) (shape : b = false → 0 < h.rank r) :
    B.Describes ε (h.socket b (h.token r))
      (Contact.markAt (h.pack.1.1,b,r.val),Plugs.access ((h.pack.1.1,S),b,r.val)) :=
  ⟨B.admit_socket (e := h.token r) rfl l b shape,
    h.socket_named (e := h.token r) rfl (B.known l) b shape,
    h.virtual_access lib stored (B.known l) b shape⟩

theorem read_entry (price : Rays.Charges) (lib : Valid h L)
    (stored : Materialized (k,L,h.pack.1.1) S) (base : Tree.Chart G s R)
    (showing : Tour.Realizes G B.activeAt rot rank)
    (vr : Tour.ReadsRank (Tour.room n m) c₀ ρ rank)
    (l : B.sense false r) (s : B.sense false w) (level : h.rank r = h.rank w+1) :
    let result := Rays.evaluate ρ (Records.order (cells h S R,r.val,w.val))
    result.1 = (B.view false).virtual.A r w ∧ result.2 ≤ Records.entryCost price c₀ := by
  have tie : h.age (h.socket false (h.token r)) + h.age (h.socket true (h.token w)) = 2*k+1 := by
    change h.age (h.upper r false) + h.age (h.lowerFace w false) = _
    rw [h.lower_age]
    have := h.upper_age (r := r) (by omega) false
    omega
  have get := B.packed_info base (B.tell_virtual lib stored l false (by omega))
    (B.tell_virtual lib stored s true (by simp)) tie
  rw [B.corner l s level]
  exact get.evaluated_s lib base showing vr price

end Bag
end GMP.Panels.FrozenChart
