import GMP.Queries.Tracks.Issued
import GMP.Queries.Posts.Short
import GMP.Inspect.Lift

/-!
# The H1 search service

A single machine works at every input size. Its history and the
current graph define the value of each query, even when a retired
row is still stored under its old pairing.
-/

namespace GMP.Records

open GMP.Queries

structure Machine (E : Type) where
  fee : Fees
  engine : Tracks.Engine (fee.bus E)

theorem machine (E : Type) : Nonempty (Machine E) := by
  obtain ⟨fee⟩ := fees
  obtain ⟨e⟩ := Tracks.build (fee.bus E)
  exact ⟨fee,e⟩

namespace Machine

variable {E : Type} (z : Machine E)

def control (step : Posts.Step z.engine.sys) : Posts.Control z.engine.sys :=
  ⟨lift E (decode 2),lift E (computed routeCode),step⟩

def extra : Posts.Extras z.engine.sys := ⟨lift E (computed choiceCode),lift E revise⟩

end Machine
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

open GMP.Cords GMP.Queries
open GMP.Queries.Tracks (Pairs)
variable {α β : Ticket} {u₁ u₂ : Couple}

open GMP.Four (Pattern Quad)
open GMP.Records (Twin Details)
open GMP.Queries.Tracks (Badge)
variable {pairing : Pattern} {slot : Tracks.Badge} {aid : Bool}
  {accept accept' : Row n m → Pattern → Prop}
  {array : Posts.ArrayOf Tracks.Badge} {tax : Records.Fees}

structure Study {aux : Type} (cpu : Records.Machine aux) where
  prepared : h.Bag → aux → Prop
  positive : 0 < k
  sizes : Bounds.Input n m (2*k+1) (Tracks.dates n (2*k+1))
  library : Library
  lib : Valid h library
  store : Plugs.Store
  stored : Materialized (k,library,h.pack.1.1) store
  rows : Array Tree.Row
  base : Tree.Chart G s rows
  geometry : h.Geometry store

variable {aux : Type} {cpu : Records.Machine aux} {env : Records.Desk aux} {ℓ ℓ' : Tracks.Ledger G} {Z : Commit.Positions (Row n m)}
  {ids : Array ℕ} {data : Tour.History.Data} {sel : ℕ} {ban : Classes.Ban}

namespace Study
variable {h} (F : h.Study cpu)

noncomputable def batch :
    Tracks.Batch (cpu.fee.bus aux) cpu.engine.sys G (2*k+1) (Records.treeBlock n) where
  sizes := F.sizes
  level := h.rank
  unpaired := freshCount n m
  charge := cpu.fee.rate (Time.width n)
  complete := (cpu.engine.correct G _ F.sizes).some

def allow (B : h.Bag) (ℓ : Tracks.Ledger G) := F.geometry.permit B (ℓ.pos ℓ.time)

noncomputable def date (diary : B.Diary ℓ) : Tracks.Date F.batch where
  history := ℓ
  base := (B.view false).initial
  extra := 0
  labels := h.Logged F.store (F.allow B ℓ)
  files := fun y => F.prepared B y.1 ∧ y.2 = Bag.cells h F.store F.rows
  count := fun a _ => fresh_le _ _ a
  admit := fun _ log => B.admits F.positive F.lib F.stored diary log

def openAt (B : h.Bag) (ℓ : Tracks.Ledger G) :=
  B.pending F.store (ℓ.pos ℓ.time) (F.allow B ℓ)

end Study
end GMP.Panels.FrozenChart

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
variable (diary : B.Diary ℓ) {claim : Posts.Condition (numRows n m)}
  {step : Posts.Step cpu.engine.sys}
  {guide : Short.Guide (B.view false).virtual}

theorem balance : F.batch.plan.hunt + cpu.fee.rate (Time.width n) + 80 ≤ F.batch.plan.price :=
  F.batch.local_pay

include diary

theorem contents (inDate : (F.date diary).site.config env) :
    Records.tables (Records.strip env) = Bag.cells h F.store F.rows ∧
    Tour.ReadsRank (Tour.room n m) (Records.Fees.visit (Time.width n))
      (Records.index (Records.strip env)) (ℓ.pos ℓ.time) := by
  obtain ⟨y,ids,D,files,snap,rfl⟩ := inDate
  exact ⟨files.2,Tour.History.Snapshot.current_spec snap⟩

theorem routed (msg : B.Inquiry false D₁ r w sel ban)
    (inDate : (F.date diary).site.config env)
    (log : h.Logged F.store (F.allow B ℓ) array) :
    Posts.Requests (F.date diary).site D₁ env array (B.inquiry false r w sel ban)
      (B.assess F.store (ℓ.pos ℓ.time) r w sel) := by
  obtain ⟨y,ids,D,files,snap,rfl⟩ := inDate
  obtain ⟨z,T⟩ := y
  have eq : T = Bag.cells h F.store F.rows := files.2
  subst T
  apply Tracks.requests (x := F.date diary) msg.refines snap log
  intro b
  refine ⟨?_,(B.filterAt r w sel b).1,?_⟩
  · change 2*(h.rank r-1)+b.toNat < 2*(2*k+1)
    have := h.rank_bound r
    have := Bool.toNat_le b
    have := F.positive
    omega
  intro j hj
  refine ⟨B.dispatchAt F.store r w sel b,msg.dispatch_size F.lib F.stored b,?_,?_⟩
  · rw [← msg.answer hj b F.store]
    exact Records.supplied cpu.fee
  intro i valid u present
  exact Cords.answer ℓ _ _ u _ _

end Study
end GMP.Panels.FrozenChart
