import GMP.Evolution.Transition
import GMP.Panels.Schedule.LocalPlans

/-!
# The fixed short-batch registry and its day invariant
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
variable {send : Records.Editor aux} {charge : ℕ} {bits : Array Bool}
  {q : aux} {Y : (B.view false).Day Z}
namespace Motion

variable {F} (motion : F.Motion send charge)

variable (start : F.Daily h.emptyBag ℓ)

noncomputable def registry : h.RegistryPlan false (cpu.dispatch send) where
  X := (B : h.Bag) × {u : Tracks.Ledger G // F.Daily B u}
  valid B x := x.1 = B
  start := ⟨h.emptyBag,ℓ,start⟩
  ready := rfl
  catalog _ x := (F.date x.2.property.diary).site.short (cpu.driver send) (k+1)
  movePrice := Records.expense n k charge
  tariff := 7 * F.batch.plan.descent (k+1) + 80
  level := fun _ _ _ => rfl
  rate := fun _ _ _ => le_rfl
  moves := by
    rintro _ ⟨B,u,daily⟩ rfl bound _ Z Y pairs
    obtain ⟨v,future,step⟩ := motion.after Y pairs daily
    refine ⟨⟨_,v,future⟩,rfl,rfl,?_⟩
    intro _ bits lo _ _
    exact motion.moves daily Y pairs future step lo bits

theorem offers :
    ∀ B x, (motion.registry start).valid B x → B.Bounded false →
      Shelf.Offers (cpu.dispatch send) (B.view false).virtual
        ((motion.registry start).catalog B x) k (some (cpu.tools send)) := by
  rintro _ ⟨B,u,daily⟩ rfl bound
  exact F.protocol daily.diary daily.reach bound (Posts.write cpu.engine.sys (Records.writer send))

theorem matches_start : Shelf.Matches (F.date start.diary).site (motion.registry start) :=
  fun _ ok => ⟨ok,le_rfl⟩

end Motion
end Study
end GMP.Panels.FrozenChart
