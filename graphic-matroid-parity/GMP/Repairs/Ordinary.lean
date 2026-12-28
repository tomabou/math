import GMP.Repairs.Write
import GMP.Common.SingleHigh

/-!
# Auxiliary calls remain below the centre

A private target forces its predecessor to be high in the same
shell. This is impossible for an ordinary predecessor. Two
predecessors reached together cannot both use such a target.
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

variable {sel : ℕ} {issue : Short.Issue} {y₀ : Records.Shelf} {c₀ : ℕ}
  {α₀ : Four.Pattern}

theorem supplemental_clear (a : Scene.supplemental h r) : B.Clear r := by
  rintro J i ⟨⟨d,read,id⟩,_,no⟩
  exact (no (a.2 d read J id)).elim

theorem supplemental_step (a : Scene.supplemental h r)
    (hit : (B.view false).virtual.A r w ≠ 0) : Scene.supplemental h w := by
  obtain ⟨_,on,level,_⟩ := B.display hit
  apply (h.supplemental_iff (B.known on)).mpr
  refine ⟨by have := a.1; omega,Bool.eq_false_iff.mpr ?_⟩
  intro hi
  obtain ⟨J,down⟩ := h.hung_at (B.known on) hi
  obtain ⟨⟨e,read,g⟩,_,no⟩ := B.force_up down hit
  exact no (a.2 e read J g)

theorem shared_plain (step : (B.view false).virtual.Reach r w)
    (left : (B.view false).virtual.A r r₃ ≠ 0) (right : (B.view false).virtual.A w r₃ ≠ 0) :
    h.suspended r₃ = false := by
  apply Bool.eq_false_iff.mpr
  intro hi
  obtain ⟨_,on,_⟩ := B.display left
  obtain ⟨J,down⟩ := h.hung_at (B.known on) hi
  exact B.one_high step J J _ (B.force_up down left) (B.force_up down right)

theorem direct_plain (latched : B.Latched w) (hit : (B.view false).virtual.A w r₃ ≠ 0) :
    h.suspended r₃ = false := by
  apply Bool.eq_false_iff.mpr
  intro hi
  obtain ⟨_,on,_⟩ := B.display hit
  obtain ⟨J,down⟩ := h.hung_at (B.known on) hi
  obtain ⟨_,_,_,low⟩ := latched
  exact (B.force_up down hit).2.2 low.2.2

theorem upper_of (l : B.sense false r) (s : B.sense false w)
    (eq : h.rank r = h.rank w) (level : h.rank r = h.rank r₃+1) (low : B.Tested r₃) :
    B.Upper r w :=
  ⟨l,s,eq,by omega,by have := low.2.2.2; omega⟩

end Bag
end GMP.Panels.FrozenChart

/-!
# A clear column uses no private targets in rule S

The live shell is untouched. Its latest scanned position,
including the base price, belongs to a strictly earlier round.
This gives a strict gap at every high exit.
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

theorem depth_separation (J : h.Peak) :
    2*h.base J.val + h.depth J < 2*k := by
  suffices ∀ i ≤ a.positions.size, 2*h.base J.val +
      GMP.Shell.Layout.depth a.positions (2*k+1) (h.topID J) i < 2*k from
    this _ le_rfl
  intro i
  induction i with
  | zero => intro; rw [GMP.Shell.Layout.depth]; have := h.start_le (h.peak J); omega
  | succ i ih =>
    intro hi
    have old := ih (by omega)
    rw [GMP.Shell.Layout.depth]
    split
    · next hit =>
      obtain ⟨x,e,_⟩ := h.scan_at hi hit.2 hit.1
      have keep := (h.peak J).1.1
      have u := (h.range keep e.1).2.2
      rw [(h.frame.date.records _ keep).1,e.2.2] at u
      have := h.past _ (h.frame.date.member keep)
      omega
    exact old

namespace Bag

variable {h} (B : h.Bag)

theorem high_gap_s (on : B.sense false r) (high : h.High J d r) :
    B.height J < d := by
  obtain ⟨e,atE,name,grade⟩ := high.facts
  have gap := (((B.at_draft atE).mp on).2 J name).1
  have no : B.count (.inl J) = 0 :=
    Nat.eq_zero_of_not_pos (fun yes => gap ⟨yes,.inl rfl⟩)
  have le := e.live.2.2
  rw [name,limit] at le
  rw [height,no]
  have := h.depth_separation J
  omega

theorem no_private (clear : B.Clear r) (hit : (B.view false).virtual.A r w ≠ 0) :
    h.suspended w = false := by
  apply Bool.eq_false_iff.mpr
  intro hi
  obtain ⟨l,s,_⟩ := B.display hit
  obtain ⟨J,down⟩ := h.hung_at (B.known s) hi
  have high := B.force_up down hit
  exact (B.high_gap_s l high).not_ge (clear J _ high)

theorem ordinary_below (clear : B.Clear r) (hit : (B.view false).virtual.A r w ≠ 0) :
    Scene.supplemental h w := by
  obtain ⟨_,s,lev,_⟩ := B.display hit
  have := h.rank_bound r
  exact (h.supplemental_iff (B.known s)).mpr ⟨by omega,B.no_private clear hit⟩

end Bag
end GMP.Panels.FrozenChart
