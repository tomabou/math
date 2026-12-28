import GMP.Correction.Selection

/-! # The row is addressed by its original slot throughout a batch -/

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

variable {sel : ℕ} {ban : Classes.Ban} {A : h.Bag} {cut : Anchor.Cuts}
  {axes : Row n m → List ℕ} {tab : Classes.Table Tracks.Badge}
namespace Bag
variable {h}

def ListedRows (h : FrozenChart G s t k a) (S : Plugs.Store)
    (tab : Classes.Table Tracks.Badge) :=
  ∀ r : Row n m, tab r.val = (h.portNo r,listed h S r,listed h S r)

theorem ListedRows.tags (tags : ListedRows h S tab) : h.Arranged tab := by
  intro i
  rw [tags i]

theorem ListedRows.slot (tags : ListedRows h S tab) {u : Tracks.Badge}
    (hold : Posts.HoldsRow tab d r u) : u = listed h S r := by
  rw [Posts.HoldsRow,tags] at hold
  exact hold.2.elim id id

noncomputable def markOn (B : h.Bag) (ε : Bool) (D₁ : Front (Row n m))
    (r w : Row n m) (sel : ℕ) (u : Tracks.Badge) : Bit :=
  if lt : u.1 < numRows n m then B.wanted ε D₁ r w sel ⟨u.1,lt⟩ else 0

theorem markOn_listed (S : Plugs.Store) :
    B.markOn ε D₁ r w sel (listed h S r₃) = B.wanted ε D₁ r w sel r₃ := by
  simp [markOn,listed]

theorem points (B : h.Bag) (ε : Bool) (D₁ : Front (Row n m)) (r w : Row n m) (sel : ℕ)
    (ban : Classes.Ban) (tags : ListedRows h S tab) :
    B.PointsTo ε D₁ r w sel ban tab (fun _ => B.markOn ε D₁ r w sel) := by
  intro b i _ u used
  rw [tags.slot used]
  exact markOn_listed S

namespace Inquiry
variable (msg : B.Inquiry ε D₁ r w sel ban)
include msg

theorem private_gate (valid : Posts.Permitted D₁ ban r₃)
    (level : h.rank r = h.rank r₃+1) (side : h.suspended r₃ = b)
    (family : Classes.family j = true) :
    Classes.gate (B.filterAt r w sel b).1 j (B.markOn ε D₁ r w sel) (listed h S r₃) =
      Tracks.atClass (h.crest r₃) (B.dispatchAt S r w sel b).1.1 +
      Tracks.atClass (h.crest r₃) (B.dispatchAt S r w sel b).1.2 := by
  rw [Classes.gate,family,markOn_listed,dispatchAt,Cords.signal]
  cases flag : (B.filterAt r w sel b).1
  · simp [Tracks.atClass]
  simp only [↓reduceIte]
  exact msg.private_hit valid level side flag

theorem dispatch_bound (S : Plugs.Store)
    (lib : Valid h L) (stored : Materialized (k,L,h.pack.1.1) S) (b : Bool) :
    Tracks.Fits n m (Bounds.length n m) (B.dispatchAt S r w sel b) := by
  obtain ⟨l,r⟩ := msg.budget b
  have fixed {v} (on : B.sense ε v) := (h.empty_live false v).mpr (B.known on)
  exact signal_fits l r (bundle_fits (h.emptyBag.body_fits lib stored (fixed msg.first)
    false (fun _ => msg.high)) (h.emptyBag.body_fits lib stored (fixed msg.second)
      false (fun _ => msg.same ▸ msg.high)) _)

end Inquiry
end Bag
end GMP.Panels.FrozenChart
