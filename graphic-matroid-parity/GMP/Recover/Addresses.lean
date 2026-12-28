import GMP.Recover.Affine
import GMP.Recover.Jump

/-!
# Two additional addresses in the same live peer list
-/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u : ℕ} {y : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}
  {W : Finset (Node n m)}

open Sum GMP.Search.Names GMP.Shell.Meta
open scoped Classical

variable {J K : h.Peak} {p : h.Loose} {g : h.Group} {z : Fin n}

variable {v : h.Tile} {d : h.Draft} {q : Option (Node n m)}
variable {b c : Bool} {r w : Row n m}

open Face.Stair

variable {c₁ c₂ : h.Terminal} {p₁ p₂ : h.Plug} {C E : SignalSpace n m}

namespace Scene

variable {h} (P : h.Scene) {e f : h.Badge}

open Commit

open GMP.Trail
variable {L : Library} {y u : Node n m} {l : ℕ} {w₁ w₂ : Row n m}


def extra (L : Library) (b : Bool) (r : Row n m) :=
  route ((L,h.pack.1.1),b,r.val)

def Addresses (L : Library) (b : Bool) (r : Row n m) : Prop :=
  ∃ w₁ ∈ P.peers r, ∃ w₂ ∈ P.peers r,
    extra (h := h) L b r = (w₁.val,w₂.val) ∧
    ∀ e, P.trial b r e = P.valueAt b r e + P.valueAt b w₁ e + P.valueAt b w₂ e

theorem unchanged_addresses (_live : P.on r) (read : h.unpack r = some (.inr d))
    (side : b = true ↔ descends h r)
    (eq : symbol d.key = h.standard d.group d.key)
    (id : extra (h := h) L b r = (r.val,r.val)) : P.Addresses L b r := by
  refine ⟨r,P.peers_self r,r,P.peers_self r,id,fun e => ?_⟩
  rw [CharTwo.add_self_eq_zero,zero_add,P.unit_contact read side,P.trial_at read,eq]

theorem raised_addresses (U : P.Permission) (live : P.on r)
    (t₁ : h.present (inl J) j) (sc : h.scanned J j x)
    (read : h.unpack r = some (.inr ⟨.inl J,j,some x,t₁,sc⟩))
    (side : b = true ↔ descends h r) (near : h.Together x y)
    (split : atom x = h.unitBasis x + h.unitBasis y)
    (routeEq : extra (h := h) L b r =
      (2 * num y + (second r).toNat,h.zeroRow J j + (second r).toNat)) :
    P.Addresses L b r := by
  have sx : P.available J j (second r) (some x) := Eq.mpr (congrArg P.on (h.at_loc read)) live
  have ready := h.ready read
  have sy := U.region _ _ _ ready x y sc sx near
  have sn := U.zero _ _ _ ready x sc sx
  have key : h.copy (.inl J) j (some y) := near.scanned sc
  have nil := h.copy_none (.inl J) j
  refine ⟨_,P.peers_add live read key sy,_,P.peers_add live read nil sn,?_,fun e => ?_⟩
  · rw [h.loc_value t₁ key,h.zero_loc t₁]
    exact routeEq
  rw [P.trial_at read,P.unit_contact read side,P.unit_slot live read side key sy,
    P.unit_slot live read side nil sn]
  exact (congrArg (fun z => P.against b r e (h.outlet (.inl J) j z)) split).trans
    (P.split_contact b r e (.inl J) j _ _)

end Scene
end GMP.Panels.FrozenChart

