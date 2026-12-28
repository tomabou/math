import GMP.Mid.Settled

/-! # Maintaining the two-name catalog up to the issued cap -/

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

variable {cpu : Records.TwoName (Press.Cabinet W)}
  {desk : Records.Desk (Press.Roll W)}
  {ask : Shelf.Get W} {O : Press.Kit W} {fee cap : ℕ} {roll : Press.Roll W}
  {bits : Array Bool}

namespace Edition
variable {h} {F : h.Edition cpu (Capped.cap n k+1)}

namespace Wired
variable (line : F.Wired O ask c fee) (start : F.deck O ask c h.emptyBag T ℓ)


noncomputable def registry : h.RegistryPlan false (cpu.dispatch (Press.send ask)) where
  X := (B : h.Bag) × (T : h.Itinerary) × {u : Tracks.Ledger G // F.deck O ask c B T u}
  valid B x := x.1 = B
  start := ⟨h.emptyBag,T,ℓ,start⟩
  ready := rfl
  catalog _ x := (F.date x.1 x.2.1 x.2.2.val).site.catalog (cpu.driver (Press.send ask))
  movePrice := Records.expense n k (Records.transport n k c)
  tariff := 7*F.batch.plan.price+80
  level := fun _ _ _ => rfl
  rate := fun _ _ _ => le_rfl
  moves := by
    rintro _ ⟨B,U,x,day⟩ rfl _ free Z Y pairs
    obtain ⟨v,future,step⟩ := line.after day free Y pairs
    refine ⟨⟨_,_,v,future⟩,rfl,rfl,?_⟩
    intro _ bits lo _ _
    exact line.moves day free Y pairs future step lo bits

theorem offers :
    ∀ B x, (line.registry start).valid B x → B.Bounded false →
      Shelf.Offers (cpu.dispatch (Press.send ask)) (B.view false).virtual
        ((line.registry start).catalog B x) k none := by
  rintro _ ⟨B,U,x,day⟩ rfl _
  exact F.supports day.flight (Press.send ask)

theorem matches_start :
    Shelf.Matches (F.date h.emptyBag T ℓ).site (line.registry start) :=
  fun _ ok => ⟨ok,le_rfl⟩

theorem probe (points : Tour.Points) (u : W) (pay : cpu.fee.entries.quote
    (Records.Fees.visit (Time.width n)) ≤ d) :
    (line.registry start).ProbeLaw (Rays.engine W cpu.atRank_checked)
      (h.stems F.library F.rows points u) F.store d := by
  apply (line.registry start).history_law cpu.atRank_checked cpu.fee.entries F.lib F.stored
    F.base points u pay
  rintro _ ⟨B,U,x,day⟩ rfl bound v low acc y ok
  change Posts.Good (F.date B U x).site v y at ok
  obtain ⟨z,_,_,state⟩ := ok.unpack
  have eq : y.2.2.2.2.2 = z := congrArg (fun t => t.2.2) state.env_eq
  have read := (F.contents state.env).2
  rw [Records.TwoName.atRank,eq]
  exact ⟨_,_,day.flight.today,read⟩

end Wired
end Edition
end GMP.Panels.FrozenChart
