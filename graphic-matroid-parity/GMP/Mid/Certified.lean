import GMP.Mid.Request

/-! # The ordinary search and its individual reply are both exact -/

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


theorem registration (flight : T.Travels false B ℓ)
    (step : Posts.Step cpu.engine.sys) :
    B.Registered false (F.date B T ℓ).site (cpu.control step) := by
  have bal := F.balance
  rw [Records.Fees.rate] at bal
  constructor
  · intro a log
    exact (show h.Printed F.store a from log).tags.tags
  · omega
  · intro D r w sel ban msg y a conf log
    exact ⟨_,F.routed flight msg conf log,
      B.points _ _ _ _ _ _ (show h.Printed F.store a from log).tags⟩
  · intro D r w sel ban msg y a conf log b i valid u hold
    have tags := (show h.Printed F.store a from log).tags
    have yes := B.kept_at msg.refines valid.1
    obtain ⟨level,_⟩ := msg.location tags.tags hold
    have addr := tags.slot hold
    have addr' : u.1 / 1 = i.val := by rw [addr,Nat.div_one]; rfl
    have size : Cords.fits n m u.2.2 := by
      rw [addr]
      exact B.body_fits F.lib F.stored yes true (by simp)
    obtain ⟨seen,rank⟩ := F.contents conf
    have read := B.gather (sel := sel) (ban := ban) cpu.fee.entries cpu.fee.where_read
      F.lib F.stored F.base flight.today seen rank msg.first msg.second msg.same yes level
      addr' size
    refine ⟨cpu.fee.inquiry (Time.width n),⟨_,_,Records.lifted (y := y) read⟩,?_⟩
    omega
  intro r w l s same pos y conf
  exact F.route l s same pos conf

theorem supports (flight : T.Travels false B ℓ) (send : Records.Editor (Thresholds.Book × aux)) :
    Dispatch.Supports (cpu.dispatch send) (B.view false).virtual
      ((F.date B T ℓ).site.catalog (cpu.driver send)) :=
  (F.registration flight _).supports rfl rfl

end Edition
end GMP.Panels.FrozenChart
