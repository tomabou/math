import GMP.Inspect.Guide
import GMP.Inspect.Odd
import GMP.Queries.Posts.Shift

/-!
# Local protocol for an actual date of a short batch

The only geometric premise in this file is the property proved
at the date of the query. The admission of old labels at later
dates is handled separately when the procedure advances.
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
variable {aux : Type} {cpu : Records.Machine aux} {env : Records.Desk aux} {ℓ ℓ' : Tracks.Ledger G} {Z : Commit.Positions (Row n m)}
  {ids : Array ℕ} {data : Tour.History.Data} {sel : ℕ} {ban : Classes.Ban}

namespace Study
variable {h} (F : h.Study cpu)
variable (diary : B.Diary ℓ) {claim : Posts.Condition (numRows n m)}
  {step : Posts.Step cpu.engine.sys}
  {guide : Short.Guide (B.view false).virtual}

include diary

theorem verified (reach : B.Reachable) (bound : B.Bounded false) :
    B.Attests F.store (ℓ.pos ℓ.time) (F.allow B ℓ)
      (B.guide F.store (ℓ.pos ℓ.time) (F.allow B ℓ)) :=
  B.attests (F.geometry.screens reach bound diary.today)

theorem protocol (reach : B.Reachable) (bound : B.Bounded false)
    (pass : Posts.Step cpu.engine.sys) :
    let D := cpu.control pass
    let H := F.batch.plan.tools D cpu.extra
    let V := (F.date diary).site.short D (k+1)
    let A := Short.inspector (F.batch.plan.service D) H
    ∃ L : Short.Guide (B.view false).virtual,
      ∃ P : Short.Protocol L V H A, (P.unit+13)*(k+2) ≤ V.price :=
  ⟨_,Posts.short_price (F.tests diary (F.verified diary reach bound) pass)⟩

theorem persisted (reach : B.Reachable) (bound : B.Bounded false)
    (Y : (B.view false).Day Z) (pairs : Corridor.Paired (k+1) Z)
    (step : ℓ.Goes ℓ' ids) (diary' : (B.next Y).Diary ℓ')
    (log : (F.date diary).labels array) :
    (F.date diary').labels array := by
  have day := diary'.today
  rw [step.rot] at day
  exact (show h.Logged F.store (F.allow B ℓ) array from log).stays
    (fun _ _ => F.geometry.persist reach bound Y pairs diary.today day)

end Study
end GMP.Panels.FrozenChart
