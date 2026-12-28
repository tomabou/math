import GMP.Pending

/-!
# Nontree terminals and tree endpoints are distinct

This permits reversing strict rank comparisons. The padding
marker is also distinct from both endpoints of every tree edge.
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

namespace Bag

variable {h} (B : h.Bag)

variable {i' j' : ℕ} {q₀ : Four.Quad ℕ}

inductive OffTree : ℕ → Prop
  | marker : OffTree n
  | endpoint (x : Node n m) (b : Bool) (ok : Ground h.roots x) (off : B.basisFlag x = false) :
      OffTree (endsOf x b)

namespace OffTree

variable {B : h.Bag}

theorem bound (h : B.OffTree i') : i' < Tour.room n m := by
  cases h with
  | marker => unfold Tour.room; omega
  | endpoint _ b ok _ => exact Tour.arc_lt _ ok.bound b

theorem unequal (off : B.OffTree i') (on : B.basisFlag x = true) (b : Bool) :
    i' ≠ endsOf x b := by
  intro eq
  cases off with
  | marker =>
    have u : n+1 ≤ endsOf x b := Tour.arc_le _ _ _
    omega
  | endpoint v a _ dead =>
    have h : v = x := edgeNo_injective (Tour.arc_inj.mp eq).1
    exact Bool.false_ne_true (dead.symm.trans (h.symm ▸ on))

theorem separate (off : B.OffTree i') (day : Tour.Realizes G B.activeAt rot rank)
    (on : B.basisFlag x = true) (b : Bool) :
    rank i' ≠ rank (endsOf x b) := by
  have hx : Ground h.roots x := chosen_ground B.exchange.subset on
  intro eq
  exact off.unequal on b (day.ordered.inj _ off.bound _ (Tour.arc_lt _ hx.bound b) eq)

end OffTree

theorem EndSlot.off {B : h.Bag} (l : B.EndSlot i' j' C) : B.OffTree i' ∧ B.OffTree j' := by
  cases l with
  | empty => exact ⟨.marker,.marker⟩
  | used x g s => exact ⟨.endpoint x false g s,.endpoint x true g s⟩

theorem RowQuad.off {B : h.Bag} (valid : B.RowQuad C q₀) (u : q₀.region i') :
    B.OffTree i' := by
  obtain ⟨_,_,a,b,_⟩ := valid.slots
  rcases u with rfl|rfl|rfl|rfl
  · exact a.off.1
  · exact a.off.2
  · exact b.off.1
  exact b.off.2

end Bag
end GMP.Panels.FrozenChart

/-!
# From the numeric limb to a path test

Strict comparisons can be reversed because the nontree terminal
cannot be a tree endpoint. The marker terms cancel in pairs.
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

namespace Bag

variable {h} (B : h.Bag)

variable {i' j' : ℕ} {q₀ : Four.Quad ℕ}

theorem wave_one (rank : ℕ → ℕ) (x : Node n m) (i : ℕ) :
    Refresh.wave rank (atom x) i = Refresh.tone rank x i := by
  simp [Refresh.wave,atom]

theorem cross_mark (day : Tour.Realizes G B.activeAt rot rank)
    (off : B.OffTree i') (ok : B.Labels α) (on : α.1 = true) :
    Rays.crossing (Cords.values rank (i',n),Cords.values rank (Cords.span (n,α))) =
      Refresh.wave rank (unitOf (n := n) (m := m) α.2) i' +
      Refresh.wave rank (unitOf (n := n) (m := m) α.2) n := by
  rcases ok.correct with nil|⟨x,eq,_,tree⟩
  · simp only [Cords.span,nil,ite_true,Cords.values,Cords.zero_right,unit_nil]
    simp [Refresh.wave]
  have active := tree.trans on
  have z : B.OffTree n := .marker
  have u := off.separate day active
  have v := z.separate day active
  have endpoints : Cords.span (n,α) = (endsOf x false,endsOf x true) := by
    simp only [Cords.span,Rays.endpoints,← eq,ite_eq_right (Names.positive x).ne']
    rfl
  rw [endpoints,← eq,unit_num,wave_one,wave_one,tone_cross off.bound z.bound]
  exact Cords.reverse (u false) (v false) (u true) (v true)

theorem limb_edge (day : Tour.Realizes G B.activeAt rot rank)
    (left : B.OffTree i') (right : B.OffTree j') (ok : B.Labels α) (on : α.1 = true) :
    Rays.crossing (Cords.values rank (i',n),Cords.values rank (Cords.span (n,α))) +
      Rays.crossing (Cords.values rank (j',n),Cords.values rank (Cords.span (n,α))) =
      Refresh.wave rank (unitOf (n := n) (m := m) α.2) i' +
      Refresh.wave rank (unitOf (n := n) (m := m) α.2) j' := by
  rw [B.cross_mark day left ok on,B.cross_mark day right ok on,add_add_add_comm,
    CharTwo.add_self_eq_zero,add_zero]

theorem limb_value (day : Tour.Realizes G B.activeAt rot rank)
    (left : B.OffTree i') (right : B.OffTree j') (ok : B.Carries u₁ C)
    (side : Cords.Uniform u₁ true) :
    Cords.touch rank (Records.limb n i' j') (Cords.leaves (n,u₁)) =
      Refresh.wave rank C i' + Refresh.wave rank C j' := by
  rw [Cords.split_edges,ok.value,readUnits,wave_add]
  dsimp only [Records.limb,Cords.leaves,Pi.add_apply]
  erw [B.limb_edge day left right ok.left side.1,B.limb_edge day left right ok.right side.2]
  exact add_add_add_comm _ _ _ _

end Bag
end GMP.Panels.FrozenChart
