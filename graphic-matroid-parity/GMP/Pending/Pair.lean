import GMP.Hinge.Law
import GMP.Records

/-!
# The two records at one row

An even slot number denotes the initial pairing. Repair changes
it to an odd number and keeps the row number recoverable by
integer division by two.
-/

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

open GMP.Cords GMP.Queries
open GMP.Queries.Tracks (Pairs)
variable {α β : Ticket} {u₁ u₂ : Couple}

open GMP.Four (Pattern Quad)
open GMP.Records (Twin Details)
open GMP.Queries.Tracks (Badge)
variable {pairing : Pattern} {slot : Tracks.Badge} {aid : Bool}
  {accept accept' : Row n m → Pattern → Prop}
  {array : Posts.ArrayOf Tracks.Badge} {tax : Records.Fees}

def docket (S : Plugs.Store) (r : Row n m) : (ℕ × Record) × ℕ := ((n,h.pack.1.1,S),r.val)

def slipID (r : Row n m) (p : Pattern) := 2*r.val + (if p = .base then 0 else 1)

def copyAt (S : Plugs.Store) (r : Row n m) (p : Pattern) (b : Bool) : Tracks.Badge :=
  let q := (h.quad S true r).perm p
  (slipID r p,h.crest r,if h.rank r % 2 = 0 then Bag.body h S true r
    else Records.limb n (q.start b) (q.stop b))

def pairAt (S : Plugs.Store) (r : Row n m) (p : Pattern) : Twin :=
  (h.portNo r,h.copyAt S r p false,h.copyAt S r p true)

theorem details_at (S : Plugs.Store) (r : Row n m) :
    Records.details (h.docket S r) = (n,h.portNo r,Bag.listed h S r) := rfl

theorem block_parity (r : Row n m) : h.portNo r / 2 = h.rank r := by
  unfold portNo
  cases h.suspended r <;> simp
  omega

theorem deposited (S : Plugs.Store) (r : Row n m) :
    Records.deposit (h.docket S r) = h.pairAt S r .base := by
  simp only [Records.deposit,h.details_at,Records.initial,h.block_parity]
  by_cases q : h.rank r % 2 = 0
  · simp only [pairAt,copyAt,slipID,ite_eq_left q,ite_true,Nat.add_zero]
    rfl
  simp only [pairAt,copyAt,slipID,ite_eq_right q,ite_true,Nat.add_zero]
  rfl

theorem repaired (S : Plugs.Store) (b : Bool) (odd : h.rank r % 2 ≠ 0) :
    Records.stitch (Records.details (h.docket S r),true,b) =
      h.pairAt S r (if b then .reverse else .across) := by
  rw [h.details_at]
  cases b <;> simp only [pairAt,copyAt,ite_eq_right odd,ite_true,Bool.false_eq_true,ite_false] <;> rfl

theorem recover_id (S : Plugs.Store) (r : Row n m) (p : Pattern) (b : Bool) :
    (h.copyAt S r p b).1 / 2 = r.val := by
  change slipID r p / 2 = _
  unfold slipID
  split <;> omega

theorem unwritten_iff (S : Plugs.Store) (r : Row n m) (p : Pattern) :
    (h.pairAt S r p).2.1.1 % 2 = 0 ↔ p = .base := by
  change slipID r p % 2 = 0 ↔ _
  unfold slipID
  by_cases eq : p = .base
  · exact iff_of_true (by rw [ite_eq_left eq]; omega) eq
  exact iff_of_false (by rw [ite_eq_right eq]; omega) eq

end GMP.Panels.FrozenChart

/-!
# Persistent contents of the two-slot table

Even on a retired row the two entries retain their names. Whether
a retired row may be consulted is governed by the active bitmap.
-/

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

open GMP.Cords GMP.Queries
open GMP.Queries.Tracks (Pairs)
variable {α β : Ticket} {u₁ u₂ : Couple}

open GMP.Four (Pattern Quad)
open GMP.Records (Twin Details)
open GMP.Queries.Tracks (Badge)
variable {pairing : Pattern} {slot : Tracks.Badge} {aid : Bool}
  {accept accept' : Row n m → Pattern → Prop}
  {array : Posts.ArrayOf Tracks.Badge} {tax : Records.Fees}

structure Logged (S : Plugs.Store) (accept : Row n m → Pattern → Prop)
    (a : Posts.ArrayOf Tracks.Badge) : Prop where
  size : a.size = numRows n m
  row : ∀ r, ∃ p, (p = .base ∨ accept r p) ∧
    Classes.table Tracks.blank a r.val = h.pairAt S r p

namespace Logged

variable {h} (log : h.Logged S accept array)
include log

theorem fixed (r : Row n m) : r.val < array.size :=
  r.isLt.trans_eq log.size.symm

theorem stays (le : ∀ r p, accept r p → accept' r p) : h.Logged S accept' array := by
  refine ⟨log.size,?_⟩
  intro r
  obtain ⟨p,old,eq⟩ := log.row r
  exact ⟨p,old.imp_right (le r p),eq⟩

theorem tags : h.Arranged (Classes.table Tracks.blank array) := by
  intro r
  obtain ⟨p,_,eq⟩ := log.row r
  rw [eq]
  rfl

theorem locate (t : Posts.HoldsRow (Classes.table Tracks.blank array) d r slot) :
    ∃ p, (p = .base ∨ accept r p) ∧ Classes.table Tracks.blank array r.val = h.pairAt S r p ∧
    ∃ b, slot = h.copyAt S r p b := by
  obtain ⟨p,ok,eq⟩ := log.row r
  refine ⟨p,ok,eq,?_⟩
  rw [Posts.HoldsRow,eq] at t
  exact t.2.elim (fun e => ⟨false,e⟩) (fun e => ⟨true,e⟩)

theorem write {p : Pattern} (ok : accept r p) :
    h.Logged S accept (array.setIfInBounds r.val (h.pairAt S r p)) := by
  refine ⟨Array.size_setIfInBounds.trans log.size,?_⟩
  intro w
  by_cases eq : r.val = w.val
  · have id := Fin.ext eq
    subst w
    refine ⟨p,.inr ok,?_⟩
    simp only [Classes.table,Array.getElem?_setIfInBounds_self,ite_eq_left (log.fixed r),
      Option.getD_some]
  obtain ⟨t,keep,old⟩ := log.row w
  refine ⟨t,keep,?_⟩
  rw [Classes.table,Array.getElem?_setIfInBounds,ite_eq_right eq]
  exact old

end Logged
end GMP.Panels.FrozenChart
