import GMP.Correction.Other
import GMP.Panels.Schedule.Opening

/-! # Four scalar thresholds for a real pivot at an opening of type S -/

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

variable {T : h.Itinerary} {cut : Anchor.Cuts} {lane limit : ℕ}
  {axes : Row n m → List ℕ} {A : h.Bag} {e₀ : h.Badge}

namespace Bag
variable {h}

variable (B : h.Bag)

def SimpleAt (B : h.Bag) (ε : Bool) := ε = false ∨ B = h.emptyBag

theorem SimpleAt.relax {B : h.Bag} (simple : B.SimpleAt ε) (l : B.sense ε r) :
    B.sense false r := by
  rcases simple with rfl|rfl
  · exact l
  exact (h.empty_live false r).mpr (h.emptyBag.known l)

theorem physical_contact (simple : B.SimpleAt ε)
    (lib : Valid h L) (stored : Materialized (k,L,h.pack.1.1) S)
    (showing : Tour.Realizes G B.activeAt rot rank)
    (l : B.sense ε e₀.row) (grade : h.rank e₀.row = d+1)
    (given : h.Shows p₁ (h.stencil (h.upperPort e₀)))
    (low : B.ordinary ε d w) (far : h.Apart e₀.row w) :
    (B.view ε).physical.A e₀ (h.token w) =
      Cords.touch rank (body h S true w)
        (Cords.leaves (n,Cords.sign (decide ((d+1)%2 = 0),p₁))) := by
  have hit := simple.relax l
  have s := simple.relax low.1
  have pos : 0 < h.rank e₀.row := by omega
  have left : B.Admitted false (h.upperPort e₀) :=
    B.admit_socket (e := e₀) rfl hit false (fun _ => pos)
  have right : B.Admitted false (h.lowerPort (h.token w)) :=
    B.admit_socket (e := h.token w) rfl s true (by simp)
  have side := h.upper_age pos e₀.actual
  change h.age (h.upperPort e₀) + h.rank e₀.row = 2*k+2 at side
  have tie : h.age (h.upperPort e₀) + h.age (h.lowerPort (h.token w)) = 2*k+1 := by
    change _ + h.age (h.lowerFace w false) = _
    rw [h.lower_age,low.2.1]
    omega
  have unit : B.Carries (Cords.sign (decide ((d+1)%2 = 0),p₁))
      (h.stencil (h.upperPort e₀)) := by
    refine B.as_pair given ?_
    intro z nz
    rw [← left.lifted_stencil lib] at nz
    rw [show (d+1)%2 = h.age (h.upperPort e₀)%2 by omega]
    exact B.lifted_side lib left.unused nz
  have opp : (!(decide ((d+1)%2 = 0))) = decide (h.rank w % 2 = 0) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq,low.2.1]
    omega
  have num := B.touch_product showing unit (B.admit_list lib stored s true (by simp))
    (Cords.same _ _) (by rw [opp]; exact h.list_side S true w)
  rw [(B.view ε).adjacent (i := d) (e := e₀) (f := h.token w)
    ⟨l,grade⟩ ⟨low.1,low.2.1⟩]
  change B.table _ _ = _
  have a : h.rank e₀.row = h.rank w+1 := by rw [low.2.1,grade]
  rw [left.formula right lib tie,h.different (B.known l) (B.known low.1) a low.2.2 far,
    CharTwo.add_self_eq_zero,add_zero]
  exact num.symm

end Bag
end GMP.Panels.FrozenChart
