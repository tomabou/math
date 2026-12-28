import GMP.Evolution.Writer
import GMP.Evolution.Daily

/-!
# Motion of the update buffer through a successful day

The editor streams the descriptors in order. An intermediate step
costs a constant. Only the concluding step prepares the list of
changed edges and appends the new tour.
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

structure Motion (send : Records.Editor aux) (charge : ℕ) where
  partialAt : h.Bag → Commit.Positions (Row n m) → ℕ → aux → Prop
  init : ∀ {B Z q}, F.prepared B q → partialAt B Z 0 q
  edit : ∀ {B : h.Bag} {Z} (Y : (B.view false).Day Z), Corridor.Paired (k+1) Z →
    ∀ {i}, i < k+1 → ∀ {q}, partialAt B Z i q → ∀ bits,
      let out := send.run (q,descriptor (h.book bits) Z i)
      if i+1 < k+1 then
        out.1.2.1 = false ∧ partialAt B Z (i+1) out.1.1 ∧ out.2 ≤ 100
      else out.1.2.1 = true ∧ F.prepared (B.next Y) out.1.1 ∧
        Tour.Edits (2*m+n) B.activeAt (B.next Y).activeAt out.1.2.2 ∧
        out.1.2.2.size ≤ 32*(2*k+1) ∧ out.2 ≤ charge

namespace Motion
variable {F} (motion : F.Motion send charge)

theorem before (Y : (B.view false).Day Z) (paired : Corridor.Paired (k+1) Z)
    (daily : F.Daily B ℓ) (le : i ≤ k) : ∃ q, motion.partialAt B Z i q := by
  induction i with
  | zero =>
    obtain ⟨q,hq⟩ := daily.files
    exact ⟨q,motion.init hq⟩
  | succ i ih =>
    obtain ⟨q,hq⟩ := ih (by omega)
    have e := motion.edit Y paired (by omega : i < k+1) hq #[]
    rw [ite_eq_left (show i+1 < k+1 by omega)] at e
    exact ⟨_,e.2.1⟩

include motion in
theorem after (Y : (B.view false).Day Z) (paired : Corridor.Paired (k+1) Z)
    (daily : F.Daily B ℓ) : ∃ ℓ', F.Daily (B.next Y) ℓ' ∧ ℓ.Following ℓ' := by
  obtain ⟨q,stage⟩ := motion.before Y paired daily le_rfl
  have e := motion.edit Y paired (Nat.lt_succ_self k) stage #[]
  rw [ite_eq_right (by omega : ¬ k+1 < k+1)] at e
  obtain ⟨_,new,edits,size,_⟩ := e
  exact daily.born Y paired ⟨_,new⟩ _ size edits

def holds (B : h.Bag) (ℓ : Tracks.Ledger G) (Z : Positions (Row n m)) (i : ℕ)
    (d : Records.Desk aux) :=
  ∃ q ids D, motion.partialAt B Z i q ∧ ℓ.Present (Tracks.wall (2*k+1)) (Tracks.span n) D ∧
    d = Tracks.status n m (2*k+1) ℓ.time (q,Bag.cells h F.store F.rows) ids D

theorem zero (daily : F.Daily B ℓ) (cfg : (F.date daily.diary).site.config env) :
    motion.holds B ℓ Z 0 env := by
  obtain ⟨⟨q,T⟩,ids,D,⟨yes,eq⟩,present,rfl⟩ := cfg
  change T = Bag.cells h F.store F.rows at eq
  subst T
  exact ⟨q,ids,D,motion.init yes,present,rfl⟩

end Motion
end Study
end GMP.Panels.FrozenChart
