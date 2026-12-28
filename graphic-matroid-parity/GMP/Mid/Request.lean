import GMP.Mid.Edition

/-! # Answering at any earlier opening -/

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

variable {desk : Records.Desk (Thresholds.Book × aux)}
namespace Edition
variable {h} (F : h.Edition cpu p) 


theorem routed (flight : T.Travels false B ℓ)
    (msg : B.Inquiry false D₁ r w sel ban)
    (inDate : (F.date B T ℓ).site.config desk)
    (print : h.Printed F.store array) :
    Posts.Requests (F.date B T ℓ).site D₁ desk array (B.inquiry false r w sel ban)
      (fun _ => B.markOn false D₁ r w sel) := by
  obtain ⟨y,ids,D,files,snap,rfl⟩ := inDate
  obtain ⟨z,Y⟩ := y
  have eq : Y = Bag.cells h F.store F.rows := files.2
  subst Y
  apply Thresholds.requests (stage := F.date B T ℓ) msg.refines snap print
  intro b
  have addr : Posts.block (B.inquiry false r w sel ban) b < 2*(2*k+1) := by
    change 2*(h.rank r-1)+b.toNat < 2*(2*k+1)
    have := h.rank_bound r
    have := Bool.toNat_le b
    have := F.positive
    omega
  refine ⟨addr,(B.filterAt r w sel b).1,?_⟩
  intro j hj
  refine ⟨B.dispatchAt F.store r w sel b,msg.dispatch_size F.lib F.stored b,?_,?_⟩
  · rw [← msg.answer hj b F.store]
    exact Records.supplied cpu.fee
  intro i hi
  exact msg.feedback flight F.lib F.stored hi (.inl rfl) print.tags hj
    (Tracks.lane (m := m) addr hj) F.printer

theorem route (l : B.sense false r) (s : B.sense false w) (same : h.rank r = h.rank w)
    (pos : 0 < h.rank r) (conf : (F.date B T ℓ).site.config desk) :
    Posts.Reads (Records.lift _ (Records.computed Records.routeCode)) desk
      (Dispatch.keys (B.view false).virtual r w) (B.verdict r w) F.batch.plan.price := by
  have read := Records.computed_reads Records.routeCode cpu.fee.where_compare (Records.strip desk)
    (Dispatch.keys (B.view false).virtual r w)
  have seen := (F.contents conf).1
  rw [Records.switch,seen] at read
  change Posts.Reads _ _ _ (Cords.classify
    (h.pack.1.1,Dispatch.keys (B.view false).virtual r w)) _ at read
  rw [B.ballot_route l s same pos] at read
  have balance := F.balance
  rw [Records.Fees.rate] at balance
  exact Records.lifted (y := desk) ⟨read.1,read.2.trans (by omega)⟩

end Edition
end GMP.Panels.FrozenChart
