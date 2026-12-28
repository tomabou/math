import GMP.Correction.Step
import GMP.Evolution.Change

/-! # The sequence of actual positions, indexed by days of the sweep -/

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


/-- A ghost history. At time `j`, `rows j` are the positions chosen to
leave that state. No old chart is stored in the array program. -/
structure Itinerary (h : FrozenChart G s t k a) where
  spot : ℕ → h.Bag
  rows : ℕ → Positions (Row n m)

namespace Itinerary
variable {h} {T : h.Itinerary}

structure Travels (T : h.Itinerary) (ε : Bool) (B : h.Bag) (ℓ : Tracks.Ledger G) : Prop where
  start : T.spot 0 = h.emptyBag
  stop : T.spot ℓ.time = B
  time : ℓ.time = B.days
  step : ∀ j < ℓ.time, ∃ Y : ((T.spot j).view ε).Day (T.rows j),
    T.spot (j+1) = (T.spot j).next Y
  tree : ∀ j ≤ ℓ.time, ℓ.tree j = (T.spot j).activeAt

def arrive (T : h.Itinerary) (len : ℕ) (Z : Positions (Row n m)) (B' : h.Bag) :
    h.Itinerary :=
  ⟨fun i => if i ≤ len then T.spot i else B',fun i => if i < len then T.rows i else Z⟩

theorem initial (h : FrozenChart G s t k a) (ε : Bool) (now : ℓ.tree 0 = h.emptyBag.activeAt)
    (zero : ℓ.time = 0) : ∃ T : h.Itinerary, T.Travels ε h.emptyBag ℓ := by
  have hn : 0 < numRows n m := by unfold numRows numRecords Tree.capacity; omega
  let w : Row n m := ⟨0,hn⟩
  refine ⟨⟨fun _ => h.emptyBag,fun _ _ => (w,w)⟩,rfl,rfl,zero,?_,?_⟩
  · intro i lt
    omega
  intro i le
  rw [show i = 0 by omega]
  exact now

namespace Travels

variable (p : T.Travels ε B ℓ)
include p

theorem after (Y : (B.view ε).Day Z) (step : ℓ.Following ℓ')
    (now : ℓ'.tree ℓ'.time = (B.next Y).activeAt) :
    (T.arrive ℓ.time Z (B.next Y)).Travels ε (B.next Y) ℓ' := by
  have st := step.time
  obtain ⟨e,go⟩ := step
  refine ⟨by simp [arrive,p.start],by simp [arrive,st],st.trans (congrArg Nat.succ p.time),?_,?_⟩
  · intro j hj
    rcases Nat.lt_succ_iff.mp (st ▸ hj : j < ℓ.time+1) |>.eq_or_lt with eq | lt
    · subst j
      simp only [arrive,le_refl,lt_self_iff_false,↓reduceIte,p.stop,
        Nat.not_succ_le_self]
      exact ⟨Y,trivial⟩
    simp only [arrive,ite_eq_left lt.le,ite_eq_left lt,ite_eq_left (show j+1 ≤ ℓ.time from lt)]
    exact p.step j lt
  intro j hj
  rcases hj.eq_or_lt with eq|lt
  · subst j
    rw [now]
    simp [arrive,st]
  have le : j ≤ ℓ.time := by omega
  simp only [arrive,ite_eq_left le,go.tree _ le,p.tree _ le]

theorem live (ij : i ≤ j) (jnow : j ≤ ℓ.time) (l : (T.spot j).sense ε r) :
    (T.spot i).sense ε r := by
  induction j,ij using Nat.le_induction with
  | base => exact l
  | succ j le ih =>
    obtain ⟨Y,e⟩ := p.step j jnow
    rw [e] at l
    exact ih (Nat.le_of_succ_le jnow) ((T.spot j).next_live Y l)

theorem persists (le : i ≤ ℓ.time) (l : B.sense ε r) : (T.spot i).sense ε r :=
  p.live le le_rfl (p.stop.symm ▸ l)

theorem tours (le : i ≤ ℓ.time) :
    Tour.Realizes G (T.spot i).activeAt ℓ.rot (ℓ.pos i) :=
  (p.tree _ le) ▸ ℓ.real _ le

theorem today : Tour.Realizes G B.activeAt ℓ.rot (ℓ.pos ℓ.time) := by
  rw [← p.stop]
  exact p.tours le_rfl

end Travels

end Itinerary
end GMP.Panels.FrozenChart
