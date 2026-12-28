import GMP.Panels.BagAnchor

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

def permits (J : h.Peak) (x : Node n m) : Prop :=
  ∀ used, h.allowed J.val (B.height J) (B.anchor J used) x

theorem vacant_permits (quiet : B.count (.inl J) = 0) (x : Node n m) :
    B.permits J x := fun used => (used.ne' quiet).elim

theorem permits_own (used : 0 < B.count (.inl J)) :
    B.permits J (B.anchor J used) :=
  fun _ => Permission.allowed.refl _ _ _

theorem permits_support (on : B.permits J x) (sc : h.scanned J j x)
    (nz : (h.visible J.val (h.active J.val x)).coeff y ≠ 0) : B.permits J y :=
  fun used => h.support_allowed (h.peak J).1 (on used) (h.source_weight sc) nz

theorem permits_extension {Q : UMP.Selection m}
    (larger : part h.group B.proposal (.inl J) ⊆ Q)
    (nz : (h.visible J.val Q).coeff y ≠ 0) : B.permits J y := by
  intro used
  rw [B.anchor_at used] at larger
  have e := h.extension (h.peak J).1 larger (h.source_weight (B.scanned_anchor used)) nz
  rw [h.level_of_scan (B.scanned_anchor used),(B.scanned_anchor used).2.2] at e
  exact e

theorem permits_nested {C : h.Bag} (higher : B.height J ≤ C.height J)
    (used : 0 < C.count (.inl J)) (on : B.permits J (C.anchor J used))
    (next : C.permits J y) : B.permits J y :=
  fun old => Permission.allowed.persist (on old) higher (next used)

variable {q : h.Batch}

theorem height_mono (ok : q.Regular B.table) (J : h.Peak) :
    B.height J ≤ (B.insertDay ok).height J :=
  Nat.add_le_add_left (B.count_mono ok _) _

theorem head_same (ok : q.Regular B.table)
    (eq : (B.insertDay ok).count (.inl J) = B.count (.inl J))
    (old : B.HeadAt J x) : (B.insertDay ok).HeadAt J x := by
  obtain ⟨i,a,b,c⟩ := old
  obtain ⟨j,jOld⟩ := (B.log.tail q).1 i
  have known : (B.insertDay ok).log.slot j = B.log.slot i := jOld
  exact ⟨j,by rw [known,a],by rw [known,eq,b],by rw [known,c]⟩

end Bag
end GMP.Panels.FrozenChart

