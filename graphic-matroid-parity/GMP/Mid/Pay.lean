import GMP.Mid.NewDate
import GMP.Mid.Write

/-! # The reserve decreases at every issued pair -/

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

noncomputable def bank (F : h.Edition cpu (cap+1)) (fee : ℕ) (T : h.Itinerary)
    (Y : (B.view false).Day Z) (ℓ ℓ' : Tracks.Ledger G) :=
  Press.balance k fee (F.date B T ℓ).reserve (F.date (B.next Y) (tomorrow T Y) ℓ').reserve

include line free in
theorem old (T : h.Itinerary) (ℓ : Tracks.Ledger G) :
    (F.date B T ℓ).reserve =
      F.extra (B.next Y)+(k+1)*fee+Tracks.bank (Tracks.wall (2*k+1)) (Tracks.span n) ℓ.time := by
  change F.extra B + _ = _
  rw [line.extra,line.extra,Press.decline free]
  rfl

attribute [local irreducible] Press.send Tracks.commit

include line booked future free paired step lo in
theorem update (lt : i < k+1) (started : waiting F O ask c T ℓ Y i desk) (bits : Array Bool) :
    let v := (Records.writer (Press.send ask)).run (desk,descriptor (h.book bits) Z i)
    v.2 + bank F fee T Y ℓ ℓ' (i+1) ≤
        Records.feeAt n k (Records.transport n k c) i + bank F fee T Y ℓ ℓ' i ∧
      if i+1 < k+1 then v.1.2 = false ∧ waiting F O ask c T ℓ Y (i+1) v.1.1
      else v.1.2 = true ∧ Posts.Change F.batch.plan (F.date B T ℓ).site
        (F.date (B.next Y) (tomorrow T Y) ℓ').site D₁ v.1.1 := by
  obtain ⟨q,ids,D,pre,seen,rfl⟩ := started
  have e := line.makes.action Y paired lt (by simp [tomorrow,Itinerary.arrive]) pre bits
  have saved := line.old free Y T ℓ
  by_cases before : i < k
  · rw [ite_eq_left (by omega : i+1 < k+1)] at e
    obtain ⟨no,next,fee₀⟩ := e
    simp only [Records.feeAt,ite_eq_left before,ite_eq_left (by omega : i+1 < k+1),
      Records.calendar_wait _ no]
    exact ⟨Press.pay_wait before (by rw [saved];omega) fee₀,True.intro,_,_,_,next,seen,rfl⟩
  have last : i = k := by omega
  subst i
  rw [ite_eq_right (lt_irrefl (k+1))] at e
  obtain ⟨yes,ok,ed,bound,fee₀⟩ := e
  have result := line.advance booked free Y future step lo ok seen ed bound
  simp only [Records.feeAt,ite_eq_right (lt_irrefl k),ite_eq_right (lt_irrefl (k+1)),
    Records.calendar_finish _ yes]
  have pay : Printer.changes B false c = Records.transport n k c := by
    simp [Printer.changes,Printer.multiple,Records.transport]
  rw [pay] at fee₀
  exact ⟨Press.pay_done fee₀ result.2 saved rfl,True.intro,result.1⟩

end Wired
end Edition
end GMP.Panels.FrozenChart
