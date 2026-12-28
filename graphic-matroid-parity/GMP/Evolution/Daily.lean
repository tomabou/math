import GMP.Evolution.Change
import GMP.Inspect.Protocol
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
variable {aux : Type} {cpu : Records.Machine aux} {env : Records.Desk aux} {ℓ ℓ' : Tracks.Ledger G} {Z : Commit.Positions (Row n m)}
  {ids : Array ℕ} {data : Tour.History.Data} {sel : ℕ} {ban : Classes.Ban}

namespace Study
variable {h} (F : h.Study cpu)

structure Daily (B : h.Bag) (ℓ : Tracks.Ledger G) : Prop where
  diary : B.Diary ℓ
  reach : B.Reachable
  time : ℓ.time = B.days
  files : ∃ y, F.prepared B y
  store : ∃ D, ℓ.Present (Tracks.wall (2*k+1)) (Tracks.span n) D

namespace Daily
variable {F} (q : F.Daily B ℓ)

include q in
theorem limit : ℓ.time < Tracks.dates n (2*k+1) := q.time.trans_lt B.within_dates

include q in
theorem born (Y : (B.view false).Day Z) (paired : Corridor.Paired (k+1) Z)
    (files : ∃ y, F.prepared (B.next Y) y)
    (ids : Array ℕ) (bound : ids.size ≤ 32*(2*k+1))
    (ed : Tour.Edits (2*m+n) B.activeAt (B.next Y).activeAt ids) :
    ∃ ℓ' : Tracks.Ledger G, F.Daily (B.next Y) ℓ' ∧ ℓ.Following ℓ' := by
  obtain ⟨D,seen⟩ := q.store
  have hlim := q.limit.trans_le F.sizes.horizon
  rw [← q.diary.current] at ed
  obtain ⟨⟨x,step,act,snap,_⟩,_⟩ := Tracks.commit_spec seen (B.next Y).spanning ed
    (Tracks.few (n := n) (m := m) bound).2 (Tracks.fits_all F.sizes hlim)
  have time : x.time = (B.next Y).days := step.time.trans (congrArg Nat.succ q.time)
  exact ⟨x,⟨q.diary.advance Y step act,.advance q.reach (B.bound_s false) Y paired,
    time,files,_,snap⟩,ids,step⟩

end Daily

omit F in
theorem survival (Y : (B.view false).Day Z) :
    (B.view false).initial.Refines ((B.next Y).view false).initial :=
  ⟨fun i hit => ((B.view false).keeps i).mpr
    (B.next_live Y ((((B.next Y).view false).keeps i).mp hit)),fun _ _ eq => eq⟩

end Study
end GMP.Panels.FrozenChart
