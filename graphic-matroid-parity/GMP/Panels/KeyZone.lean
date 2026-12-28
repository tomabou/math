import GMP.Panels.KeyPartner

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

namespace Bag

variable {h} (B : h.Bag)


theorem anchor_level (used : 0 < B.count (.inl J)) :
    h.level (B.anchor J used) = B.height J := (B.scanned_anchor used).2.2

theorem anchor_one (used : 0 < B.count (.inl J)) :
    h.weight J.val B.proposal (B.anchor J used) = 1 := by
  have info := B.scanned_anchor used
  have eq := B.anchor_at used
  rw [h.peak_part] at eq
  have z := h.diagonal (h.peak J) info.1 info.2.1
  rw [← eq,weight,h.zone_part (h.peak J).1.1] at z
  exact z

theorem anchor_mem (used : 0 < B.count (.inl J)) :
    B.anchor J used ∈ h.zone J.val B.proposal :=
  (Pf.exposed (show h.weight J.val B.proposal (B.anchor J used) ≠ 0 by
    rw [B.anchor_one used]; exact one_ne_zero)).1

theorem anchor_visible (used : 0 < B.count (.inl J)) :
    h.projected J.val B.proposal (B.anchor J used) = 1 := by
  rw [projected,B.anchor_level,B.height_target,ite_eq_left rfl,B.anchor_one]

noncomputable def pocket (J : h.Peak) (used : 0 < B.count (.inl J)) :=
  (h.zone J.val B.proposal).erase (B.anchor J used)

theorem regular_pocket (used : 0 < B.count (.inl J)) : Pf.value t (B.pocket J used) ≠ 0 := by
  have e := B.anchor_one used
  rw [weight,Pf.co,ite_eq_left (B.anchor_mem used)] at e
  exact e.symm ▸ one_ne_zero


end Bag
end GMP.Panels.FrozenChart

