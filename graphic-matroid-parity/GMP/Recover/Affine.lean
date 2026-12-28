import GMP.Panels.RealDirectory
import GMP.Recover.Correction

/-!
# Trial contacts in terms of three ordinary contacts

An affine response has a constant term. Adding the vacant copy
exactly once preserves that term in a sum of two virtual columns.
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


noncomputable def valueAt (b : Bool) (r : Row n m) (e : h.Badge) :=
  strand P.physical.A b (h.token r) e

theorem unit_contact (read : h.unpack r = some (.inr d))
    (side : b = true ↔ descends h r) (e : h.Badge) :
    P.valueAt b r e = P.against b r e (h.outlet d.group d.step (h.standard d.group d.key)) := by
  have eq := P.swing (e := h.token r) read side e
  change P.valueAt b r e = P.against b r e
    (h.outlet d.group d.step (h.encoding d.group d.key false)) at eq
  rwa [h.standard_signal] at eq

theorem unit_slot (live : P.on r) (read : h.unpack r = some (.inr d))
    (side : b = true ↔ descends h r)
    (key : h.copy d.group d.step q) (on : P.on (h.loc d.group d.step (second r) q))
    (e : h.Badge) :
    P.valueAt b (h.loc d.group d.step (second r) q) e =
      P.against b r e (h.outlet d.group d.step (h.standard d.group q)) := by
  have mem := P.peers_add live read key on
  have form := side.trans (same_descend ((P.peers_mem live).mp mem).1)
  rw [P.unit_contact (h.loc_read (h.ready read) key) form,P.against_peer live mem]

theorem split_contact (b : Bool) (r : Row n m) (e : h.Badge) (g : h.Group) (j : ℕ)
    (C E : SignalSpace n m) :
    P.against b r e (h.outlet g j (C + E)) =
      P.against b r e (h.outlet g j C) + P.against b r e (h.outlet g j E) +
        P.against b r e (h.outlet g j 0) := by
  unfold against
  split
  · obtain ⟨F,eq,_⟩ := P.good.line (if b then h.upperPort e else h.lowerPort e) g j
    rw [eq (C+E),eq C,eq E,map_add]
    generalize P.A _ _ = z
    rw [show z + F C + (z + F E) = z + z + (F C + F E) by ac_rfl,
      CharTwo.add_self_eq_zero,zero_add,add_comm]
  simp

end Scene
end GMP.Panels.FrozenChart

