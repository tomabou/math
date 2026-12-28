import GMP.Repairs.Support

/-!
# Faithfulness of the report returned with a successful inspection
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

variable {ban : Classes.Ban} {code : ℕ}

def Reports (S : Plugs.Store) (rank : ℕ → ℕ) (accept : Row n m → Pattern → Prop)
    (D : Front (Row n m)) (r w : Row n m) (sel : ℕ) (ban : Classes.Ban)
    (claim : Posts.Condition (numRows n m)) :=
  ∀ a i u, h.Logged S accept a → B.offer S rank D r w sel ban a i u →
    claim (Posts.outstanding (B.pending S rank accept) D a) i
      (Posts.emit (B.response S rank r w i u) (D.tint i).val)

namespace Inquiry

variable {B} (msg : B.Inquiry false D₁ r w sel ban)
  (lib : Valid h L) (stored : Materialized (k,L,h.pack.1.1) S)
  (day : Tour.Realizes G B.activeAt rot rank)

include msg lib stored day

theorem exact_report (test : (h.rank r-1) % 2 = 0 ∨
    B.purpose r w sel = 1 ∧ B.Latched w) :
    B.Reports S rank accept D₁ r w sel ban (fun _ =>
      Posts.CorrectAt (B.view false).virtual D₁ r w (B.purpose r w sel)) := by
  intro a i u log hit
  refine ⟨fun zero => ?_,rfl⟩
  have bad := msg.duplicate lib stored day log hit zero
  rcases test with even|⟨e,l⟩
  · exact bad.tested.2.2.2 (by rw [bad.level,Nat.add_sub_cancel] at even; exact even)
  exact (bad.right (by omega)).1 l

end Inquiry

namespace Attests

variable {B} {guide : Short.Guide (B.view false).virtual}
  (ver : B.Attests S rank accept guide)
  (lib : Valid h L) (stored : Materialized (k,L,h.pack.1.1) S)
  (day : Tour.Realizes G B.activeAt rot rank)
include ver lib stored day

theorem single (msg : B.Inquiry false D₁ r w sel ban)
    (line : sel = 0 ∧ B.Clear r ∨ sel = 1 ∧ B.Clear w) :
    B.Reports S rank accept D₁ r w sel ban (Posts.oneHit guide D₁ r w sel) := by
  intro a i u log hit
  refine ⟨rfl,fun zero => ?_⟩
  have id : B.purpose r w sel = sel := by rcases line with ⟨rfl,_⟩|⟨rfl,_⟩ <;> rfl
  have test : B.wanted false D₁ r w sel i = 0 := by rw [wanted,id]; exact zero
  have bad := msg.duplicate lib stored day log hit test
  apply ver.obstacle bad.tested (bad.upper msg) bad.level _ hit.1.1
  · apply bad.outstanding hit.1.1
    rcases line with ⟨rfl,_⟩|⟨rfl,_⟩ <;> rfl
  rcases line with ⟨rfl,c⟩|⟨rfl,c⟩
  · exact .inl ⟨rfl,bad.leftLine msg c (by omega)⟩
  exact .inr ⟨rfl,bad.rightLine msg c (by omega)⟩

theorem masked (msg : B.Inquiry false D₁ r w 4 (true,(D₁.tint r₁).val))
    (forced : B.forced r w) (nz : (B.view false).virtual.A w r₁ ≠ 0) :
    B.Reports S rank accept D₁ r w 4 (true,(D₁.tint r₁).val)
      (Posts.hiddenHit guide D₁ r w r₁) := by
  intro a i u log hit
  exact ⟨rfl,fun zero => ver.hidden msg forced nz hit.1 (msg.duplicate lib stored day log hit zero)⟩

end Attests
end Bag
end GMP.Panels.FrozenChart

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

variable {ban : Classes.Ban} {code : ℕ}

namespace Attests
variable {B} {guide : Short.Guide (B.view false).virtual}
  (ver : B.Attests S rank accept guide)
include ver

theorem joint (lib : Valid h L) (stored : Materialized (k,L,h.pack.1.1) S)
    (day : Tour.Realizes G B.activeAt rot rank)
    (msg : B.Inquiry false D₁ r w 2 ban)
    (step : (B.view false).virtual.Reach r w)
    (id : B.purpose r w 2 = 2) (l : B.Clear r) (s : B.Clear w) :
    B.Reports S rank accept D₁ r w 2 ban (Posts.sumHit guide D₁ r w) := by
  intro a i u log hit
  have dup (eq : (B.view false).virtual.A r i + (B.view false).virtual.A w i = 0) :
      B.Duplicate S rank accept a r w i 2 u := by
    apply msg.duplicate lib stored day log hit
    rw [wanted,id]
    exact eq
  refine ⟨rfl,?_,?_⟩
  · intro left right
    have bad := dup (by rw [left,right,add_zero])
    have selected := bad.choose msg lib stored day id left hit.1.1
    apply ver.obstacle bad.tested (bad.upper msg) bad.level _ hit.1.1 selected
    split
    · exact .inl ⟨rfl,bad.leftLine msg l (by omega)⟩
    exact .inr ⟨rfl,bad.rightLine msg s (by omega)⟩
  intro x y
  have bad := dup ((show ∀ x y : Bit, x ≠ 0 → y ≠ 0 → x+y = 0 by decide) _ _ x y)
  exact ver.twin msg step bad id l s hit.1.1 x y

end Attests
end Bag
end GMP.Panels.FrozenChart
