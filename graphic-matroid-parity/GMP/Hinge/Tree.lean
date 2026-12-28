import GMP.Hinge.Leaves

/-!
# Extracting tree supports for nonvanishing entries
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

namespace Bag

variable {h} (B : h.Bag)

theorem has_rep (y : B.Carries u₁ C) (sides : Cords.Uniform u₁ true) (nz : C ≠ 0) :
    Nonempty (B.Rep C) := by
  have val := y.value
  unfold readUnits at val
  rcases y.left.correct with left | ⟨x,ex,_,tx⟩
  · rw [left,unit_nil,zero_add] at val
    rcases y.right.correct with right | ⟨z,ez,_,tz⟩
    · rw [right,unit_nil] at val
      exact (nz val).elim
    rw [← ez,unit_num] at val
    exact ⟨⟨.one ⟨z,tz.trans sides.2⟩,trivial,val⟩⟩
  rw [← ex,unit_num] at val
  rcases y.right.correct with right | ⟨z,ez,_,tz⟩
  · rw [right,unit_nil,add_zero] at val
    exact ⟨⟨.one ⟨x,tx.trans sides.1⟩,trivial,val⟩⟩
  rw [← ez,unit_num] at val
  refine ⟨⟨.pair ⟨x,tx.trans sides.1⟩ ⟨z,tz.trans sides.2⟩,?_,val⟩⟩
  intro eq
  have e : x = z := congrArg Subtype.val eq
  apply nz
  rw [val,e]
  funext j
  simp [CharTwo.add_self_eq_zero]

noncomputable def rep (lib : Valid h L) (stored : Materialized (k,L,h.pack.1.1) S)
    (live : B.sense false r) (b : Bool) (shape : b = false → 0 < h.rank r)
    (even : h.rank r % 2 = 0) (nz : h.stencil (h.socket b (h.token r)) ≠ 0) :
    B.Rep (h.stencil (h.socket b (h.token r))) :=
  Classical.choice (B.has_rep (B.admit_list lib stored live b shape)
    (by rw [← decide_eq_true even]; exact h.list_side _ _ _) nz)

end Bag
end GMP.Panels.FrozenChart

