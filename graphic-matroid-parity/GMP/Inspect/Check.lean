import GMP.Inspect.Date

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

include diary

theorem inspect (msg : B.Inquiry false D₁ r w sel ban)
    (honest : B.Reports F.store (ℓ.pos ℓ.time) (F.allow B ℓ) D₁ r w sel ban claim) :
    Posts.Check (F.date diary).site D₁ (Records.lift aux (Records.decode 2)) (F.openAt B ℓ)
      (B.inquiry false r w sel ban) (B.wanted false D₁ r w sel) claim := by
  have balance := F.balance
  refine ⟨by omega,?_⟩
  intro y a conf log
  have logged : h.Logged F.store (F.allow B ℓ) a := log
  obtain ⟨seen,vr⟩ := F.contents diary conf
  refine ⟨_,F.routed diary msg conf logged,?_,?_⟩
  · intro i eligible nz
    exact msg.cover F.lib F.stored diary.today logged eligible nz
  intro i eligible u found
  have present : B.offer F.store (ℓ.pos ℓ.time) D₁ r w sel ban a i u := ⟨eligible,found⟩
  obtain ⟨on,lev,p,b,rfl⟩ := msg.selected logged present
  have read := B.gather (sel := sel) (ban := ban) cpu.fee.entries cpu.fee.where_read
    F.lib F.stored F.base diary.today seen vr msg.first msg.second msg.same on lev
    (h.recover_id F.store i p b) (B.copy_fits F.lib F.stored on p b)
  refine ⟨cpu.fee.inquiry (Time.width n),_,Records.lifted (y := y) read,rfl,honest _ _ _ logged present,?_⟩
  rw [Records.Fees.rate] at balance
  omega

theorem exact_test (msg : B.Inquiry false D₁ r w sel ban)
    (test : (h.rank r-1)%2 = 0 ∨ B.purpose r w sel = 1 ∧ B.Latched w) :
    B.Searched false (F.date diary).site (cpu.control step) D₁ r w sel ban :=
  F.inspect diary msg (msg.exact_report F.lib F.stored diary.today test)

theorem repair (ver : B.Attests F.store (ℓ.pos ℓ.time) (F.allow B ℓ) guide) :
    Posts.Repairs (F.date diary).site cpu.extra (F.openAt B ℓ) (k+1) guide := by
  intro y a conf log t act ok
  obtain ⟨seen,vr⟩ := F.contents diary conf
  rw [ver.decision] at ok
  obtain ⟨i,u,pos,read,logged,dec⟩ := B.revision cpu.fee F.lib F.stored diary.today seen vr
    (accept := F.allow B ℓ) log act ok
  refine ⟨i,u,cpu.fee.edit (Time.width n),pos,Records.lifted (y := y) read,logged,dec,?_⟩
  have e := F.batch.spare (i := k+1) (by omega)
  have eq : F.batch.charge = cpu.fee.rate (Time.width n) := rfl
  rw [eq,Records.Fees.rate] at e
  exact le_trans (Nat.add_le_add_left (Nat.add_le_add_right
    (Nat.add_le_add_right (by omega) _) _) _) e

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

include diary

theorem route (l : B.sense false r) (s : B.sense false w) (same : h.rank r = h.rank w)
    (pos : 0 < h.rank r) (conf : (F.date diary).site.config env) :
    Posts.Reads (Records.lift aux (Records.computed Records.routeCode)) env
      (Dispatch.keys (B.view false).virtual r w) (B.verdict r w) F.batch.plan.price := by
  have read := Records.computed_reads Records.routeCode cpu.fee.where_compare (Records.strip env)
    (Dispatch.keys (B.view false).virtual r w)
  have seen := (F.contents diary conf).1
  rw [Records.switch,seen] at read
  change Posts.Reads _ _ _ (Cords.classify
    (h.pack.1.1,Dispatch.keys (B.view false).virtual r w)) _ at read
  rw [B.ballot_route l s same pos] at read
  have balance := F.balance
  rw [Records.Fees.rate] at balance
  exact Records.lifted (y := env) ⟨read.1,read.2.trans (by omega)⟩

theorem choose (l : B.sense false r) (s : B.sense false w) (same : h.rank r = h.rank w)
    (pos : 0 < h.rank r) (conf : (F.date diary).site.config env) :
    Posts.Reads cpu.extra.kind env (Dispatch.keys (B.view false).virtual r w)
      (Records.tag (B.slipAt r,B.slipAt w)) F.batch.plan.price := by
  have read := Records.computed_reads Records.choiceCode cpu.fee.where_mode (Records.strip env)
    (Dispatch.keys (B.view false).virtual r w)
  have seen := (F.contents diary conf).1
  rw [Records.choice,Records.switch,seen] at read
  change Posts.Reads _ _ _ (Records.tag (Cords.pair
    (h.pack.1.1,Dispatch.keys (B.view false).virtual r w))) _ at read
  rw [B.ballot_pair l s same pos] at read
  have balance := F.balance
  rw [Records.Fees.rate] at balance
  exact Records.lifted (y := env) ⟨read.1,read.2.trans (by omega)⟩

end Study
end GMP.Panels.FrozenChart
