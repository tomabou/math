import GMP.Evolution.Motion

/-!
# Compatibility with registration under changing colors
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
variable (daily : F.Daily B ℓ) (Y : (B.view false).Day Z)
  (pairs : Corridor.Paired (k+1) Z) (future : F.Daily (B.next Y) ℓ')
  (step : ℓ.Following ℓ') (lo : ((B.next Y).view false).initial.Refines D₁)

include pairs step lo in
theorem advance (ok : F.prepared (B.next Y) q)
    (seen : ℓ.Present (Tracks.wall (2*k+1)) (Tracks.span n) data)
    (ed : Tour.Edits (2*m+n) B.activeAt (B.next Y).activeAt ids)
    (bound : ids.size ≤ 32*(2*k+1)) :
    let h₁ := 2*k+1
    let fees := Tracks.cost (Time.width n)
    let a := Tracks.commit (data,ids)
    let d := Tracks.status n m h₁ ℓ.time (q,Bag.cells h F.store F.rows) a.1.1 a.1.2
    Posts.Change F.batch.plan (F.date daily.diary).site (F.date future.diary).site D₁ d ∧
      a.2 + (F.date future.diary).reserve ≤ h₁ * fees + (F.date daily.diary).reserve := by
  rw [← daily.diary.current,← future.diary.current] at ed
  have goes := step.aligned ed
  have enough := Tracks.fits_all F.sizes (future.limit.le.trans F.sizes.horizon)
  have fit := (Tracks.few (n := n) (m := m) bound).2
  obtain ⟨snap,eq,pay⟩ := step.step seen ed fit enough
  have stored : (F.date future.diary).files (q,Bag.cells h F.store F.rows) := ⟨ok,rfl⟩
  refine ⟨?_,?_⟩
  · rw [eq]
    refine Tracks.Date.change goes snap stored ((survival Y).trans lo) lo ?_ bound
    exact fun _ => F.persisted daily.diary daily.reach (B.bound_s false) Y pairs goes future.diary
  have cost := Tracks.pay_bounds (by omega : 0 < 2*k+1) bound (Time.width n)
  simp only [Tracks.Date.reserve,date,Nat.zero_add]
  exact pay.trans (Nat.add_le_add_right cost _)

end Motion
end Study
end GMP.Panels.FrozenChart
