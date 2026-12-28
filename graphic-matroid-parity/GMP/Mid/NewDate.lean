import GMP.Mid.Wiring

/-! # A new schedule date after the final descriptor -/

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
variable {h} (F : h.Edition cpu (cap+1))

namespace Wired
variable {F} (line : F.Wired O ask c fee) (booked : F.deck O ask c B T ℓ)
  (free : B.days < cap) (Y : (B.view false).Day Z) (paired : Corridor.Paired (k+1) Z)
  (future : F.deck O ask c (B.next Y) (tomorrow T Y) ℓ')
  (step : ℓ.Following ℓ') (lo : ((B.next Y).view false).initial.Refines D₁)

theorem wall (k cap : ℕ) :
    Press.wall k cap false = Tracks.wall (2*k+1) := by
  simp [Press.wall,Press.width,Press.turns]

include line booked future free step lo in
theorem advance
    (ok : F.printer.online O false ask c (B.next Y) (tomorrow T Y) roll)
    (seen : ℓ.Present (Tracks.wall (2*k+1)) (Tracks.span n) data)
    (ed : Tour.Edits (2*m+n) B.activeAt (B.next Y).activeAt ids)
    (bound : ids.size ≤ 4*Printer.multiple B false*(2*k+1)) :
    let run := Tracks.commit (data,ids)
    let z := Thresholds.status n m k (cap+1) ℓ.time (roll,Bag.cells h F.store F.rows)
      run.1.1 run.1.2
    Posts.Change F.batch.plan (F.date B T ℓ).site
        (F.date (B.next Y) (tomorrow T Y) ℓ').site D₁ z ∧
      run.2 + Tracks.bank (Tracks.wall (2*k+1)) (Tracks.span n) ℓ'.time ≤
        (2*k+1)*Tracks.cost (Time.width n) +
          Tracks.bank (Tracks.wall (2*k+1)) (Tracks.span n) ℓ.time := by
  have a := Printer.Daybook.commit booked Y line.shape line.bound free step future
    (wall k cap ▸ seen) ed bound
  rw [wall] at a
  obtain ⟨goes,snap,eq,pay⟩ := a
  have stored : (F.date (B.next Y) (tomorrow T Y) ℓ').files (roll,Bag.cells h F.store F.rows) :=
    ⟨line.read.mpr ok,rfl⟩
  refine ⟨?_,?_⟩
  · rw [eq]
    refine Thresholds.Date.change goes snap ?_ ?_ stored ((Study.survival Y).trans lo)
    · change Thresholds.Follows (k+1) ℓ.time (F.printer.pages T)
        (F.printer.pages (tomorrow T Y))
      rw [booked.flight.time]
      exact F.printer.saved _ _ _ _
    change Thresholds.Listed n (k+1) ℓ'.time (F.printer.pages (tomorrow T Y)) roll.1
    rw [future.flight.time]
    exact ok.1
  simpa only [Press.width,Press.turns,Bool.false_eq_true,↓reduceIte,one_mul] using pay

end Wired
end Edition
end GMP.Panels.FrozenChart
