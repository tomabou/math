import GMP.Evolution.Tariff

namespace GMP.Records.Machine

open GMP.Panels GMP.Queries

variable {E : Type} (cpu : Machine E) (send : Editor E)

def driver := cpu.control (Posts.write cpu.engine.sys (writer send))
def dispatch := (cpu.driver send).service Tracks.blank Tracks.badge_scalar
def tools := cpu.extra.tools (cpu.driver send) Tracks.blank Tracks.badge_scalar

end GMP.Records.Machine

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
variable (daily : F.Daily B ℓ) (Y : (B.view false).Day Z)
  (pairs : Corridor.Paired (k+1) Z) (future : F.Daily (B.next Y) ℓ')
  (step : ℓ.Following ℓ') (lo : ((B.next Y).view false).initial.Refines D₁)

noncomputable def transition (bits : Array Bool) :
    Posts.Transition (F.date daily.diary).site (F.date future.diary).site D₁
      (Records.writer send) (h.book bits) Z (k+1) (Records.expense n k charge) where
  positive := Nat.succ_pos _
  bound := Tracks.within_calendar (m := m) future.limit
  survive := lo
  persisted := by
    obtain ⟨_,goes⟩ := step
    exact fun _ => F.persisted daily.diary daily.reach (B.bound_s false) Y pairs goes future.diary
  pendingAt := motion.holds B ℓ Z
  before := fun _ => motion.zero daily
  bank := bank daily Y future
  deposit := by rw [bank,ite_eq_left (Nat.zero_le _)]; rfl
  transfer := by rw [bank,ite_eq_right (Nat.not_succ_le_self _)]; rfl
  cost := Records.feeAt n k charge
  amount := (Records.expense_eq _ _ _).le
  send := fun _ lt _ old => motion.update daily Y pairs future step lo lt old bits

include motion pairs step lo in
theorem moves (bits : Array Bool) :
    let C := (F.date daily.diary).site.short (cpu.driver send) (k+1)
    let C' := (F.date future.diary).site.short (cpu.driver send) (k+1)
    Nonempty (Commit.Moves C C' D₁ (h.book bits) Z (k+1) (Records.expense n k charge)) :=
  (motion.transition daily Y pairs future step lo bits).short rfl

end Motion
end Study
end GMP.Panels.FrozenChart
