import GMP.Cords.Meeting

/-!
# Constant-cost names, list indices and query selection

The read-only parameter consists of the vertex count, the
number of color channels per list and the two physical cells
for each virtual probe. The selector arithmetic does not
inspect the maintained tree.
-/

namespace GMP.Cords

open GMP.Queries.Digit (Bit)

open GMP.Cost GMP.Near.Fixed GMP.Rays GMP.Tour GMP.Plugs
open GMP.Queries
open GMP.Queries.Anchor (Tuple tokens Item)
open GMP.Queries.Tracks (Pairs)
open GMP.Shell GMP.Shell.Meta

variable {i j n m L : ℕ} {u v : Couple} {α β : Ticket}
  {p q r : Pairs} {a b : Bool} {pos rot s : ℕ → ℕ} {G : Instance (Fin n) (Fin m)}
  {A : ℕ → Bool}

open GMP.Panels.Dispatch (Request Keys)
open GMP.Bands (Slip)
open GMP.Contact (markAt markCode)

abbrev Book := ℕ × ℕ × Record

def ballot (z : ℕ × ℕ) : Bool := decide (z.2 / z.1 % 2 = 1)

def ballotCode : Formula Bit ballot := by fixed_formula

theorem read_block {t d j : ℕ} (b : Bool) (hi : j < t) :
    ballot (t,(2*d+b.toNat)*t+j) = b := by
  rw [ballot]
  dsimp only
  have pos := Nat.zero_lt_of_lt hi
  rw [Nat.mul_comm (2*d+b.toNat),Nat.mul_add_div pos,Nat.div_eq_of_lt hi]
  cases b <;> simp

def block (z : Array Meta × ℕ) :=
  2*(Meta.readAt z.1 z.2).level + (Contact.late (markAt (z.1,true,z.2))).toNat

def blockCode : Formula Bit block := by fixed_formula [markCode]

def pair (z : Array Meta × Keys) : Slip × Slip :=
  (Bands.slip (markAt (z.1,false,z.2.2.1),0),Bands.slip (markAt (z.1,false,z.2.2.2),0))

def pairCode : Formula Bit pair := by fixed_formula [Bands.slipCode,markCode]

def classify (z : Array Meta × Keys) := Bands.routing (pair z)

def classifyCode : Formula Bit classify := by fixed_formula [Bands.routingCode,pairCode]

def option (z : ℕ × Bool × Slip × Slip) : Bands.OptionAt :=
  (Bands.select (z.1,z.2.2.1.2.2,z.2.2.2.2.2),z.2)

def optionCode : Formula Bit option := by fixed_formula [Bands.selectCode]

def select (z : (ℕ × Array Meta) × Tracks.Probe) : Bands.OptionAt :=
  option (z.2.2.2.1,ballot (z.1.1,z.2.1),pair (z.1.2,z.2.2.1))

def selectCode : Formula Bit select := by fixed_formula [optionCode,ballotCode,pairCode]

def ends (z : (ℕ × Record) × Bool × ℕ) :=
  leaves (z.1.1,issue (z.1.2,z.2))

def endsCode : Formula Bit ends := by fixed_formula [leavesCode,issueCode]

def ask (z : Book × Tracks.Probe) : Tracks.Signal :=
  let a := select ((z.1.2.1,z.1.2.2.1),z.2)
  let f := Bands.pass a
  let x := (z.1.1,z.1.2.2)
  let u := ends (x,false,z.2.2.1.2.1)
  let v := ends (x,false,z.2.2.1.2.2)
  signal (z.1.1,f,bundle (z.1.1,a.1,u,v))

def askCode : Formula Bit ask := by
  fixed_formula [signalCode,bundleCode,selectCode,Bands.passCode,endsCode]

def badge (z : (ℕ × Record) × ℕ) : Tracks.Badge :=
  (z.2,(Meta.readAt z.1.2.1 z.2).shell,ends (z.1,true,z.2))

def badgeCode : Formula Bit badge := by fixed_formula [endsCode]

def duo (z : (ℕ × Record) × ℕ) : Classes.Duo Tracks.Badge :=
  (block (z.1.2.1,z.2),badge z,badge z)

def duoCode : Formula Bit duo := by fixed_formula [blockCode,badgeCode]

end GMP.Cords

/-!
# Correctness of the scalar reader under S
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

namespace Bag

variable {h} (B : h.Bag)

open GMP.Cords GMP.Queries
open GMP.Queries.Tracks (Pairs)
variable {α β : Ticket} {u₁ u₂ : Couple} {l₁ : Tracks.Ledger G}
  {tab : Classes.Table Tracks.Badge} {sel : ℕ} {ban : Classes.Ban}

def listing (h : FrozenChart G s t k a) (S : Plugs.Store) : Cords.Book :=
  (n,2*Tracks.span n,h.pack.1.1,S)

def listed (h : FrozenChart G s t k a) (S : Plugs.Store) (r : Row n m) : Tracks.Badge :=
  (r.val,h.crest r,body h S true r)

theorem posted (h : FrozenChart G s t k a) (S : Plugs.Store) (r : Row n m) :
    Cords.duo ((n,h.pack.1.1,S),r.val) =
      (h.portNo r,listed h S r,listed h S r) := rfl

theorem ballot_pair (l : B.sense false r) (s : B.sense false w) (same : h.rank r = h.rank w)
    (high : 0 < h.rank r) :
    Cords.pair (h.pack.1.1,Dispatch.keys (B.view false).virtual r w) =
      (B.slipAt r,B.slipAt w) :=
  Prod.ext (B.slipAt_upper l high (B.descends_s l))
    (B.slipAt_upper s (high.trans_eq same) (B.descends_s s))

theorem ballot_route (l : B.sense false r) (s : B.sense false w) (same : h.rank r = h.rank w)
    (high : 0 < h.rank r) :
    Cords.classify (h.pack.1.1,Dispatch.keys (B.view false).virtual r w) =
      B.verdict r w := by
  rw [Cords.classify,B.ballot_pair l s same high,B.dispatch_bit l s same]

namespace Inquiry
variable {B} (msg : B.Inquiry false D₁ r w sel ban)

include msg

theorem selection (hj : j < 2*Tracks.span n) (b : Bool) :
    let q := B.inquiry false r w sel ban
    Cords.select ((2*Tracks.span n,h.pack.1.1),Posts.block q b*(2*Tracks.span n)+j,q) =
      B.channel r w sel b := by
  have id : Posts.block (B.inquiry false r w sel ban) b = 2*(h.rank r - 1)+b.toNat := rfl
  dsimp only [Cords.select]
  rw [id,Cords.read_block b hj]
  rw [inquiry]
  dsimp only
  rw [B.ballot_pair msg.first msg.second msg.same msg.high]
  rfl

theorem answer (hj : j < 2*Tracks.span n) (b : Bool) (S : Plugs.Store) :
    let q := B.inquiry false r w sel ban
    Cords.ask (listing h S,Posts.block q b*(2*Tracks.span n)+j,q) =
      B.dispatchAt S r w sel b := by
  have e := msg.selection hj b
  dsimp only at e
  dsimp only [Cords.ask,listing]
  rw [e]
  rfl

end Inquiry

end Bag
end GMP.Panels.FrozenChart
