import GMP.Mutual.RawOffset

/-!
# Shortening a permitted exit in a committed sheet
-/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset
open Harmonic GMP.Local

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u f : ℕ} {y z : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}
  {C E : SignalSpace n m}

open Sum
open scoped Classical Matrix

open Face.Stair

variable {J K : h.Peak} {p : h.Loose} {g : h.Group}
  {c₁ c₂ : h.Terminal} {p₁ p₂ : h.Plug}
  {A L X Y : SignalSpace n m} {d : ℕ}

namespace Bag

variable {h} (B : h.Bag)

theorem busy_used (busy : 0 < B.count (inl J)) : h.used B.proposal J.val := by
  rw [used,← B.height_target,height]
  exact Nat.lt_add_of_pos_right busy

theorem head_visible (busy : 0 < B.count (inl J)) :
    (h.visible J.val B.proposal).coeff (B.anchor J busy) ≠ 0 := by
  refine h.visible_iff.mpr ⟨?_,h.untipped (B.scanned_anchor busy).2.1⟩
  rw [B.anchor_visible]
  exact one_ne_zero

theorem later_exit (sc : h.scanned J j x) (new : B.count (inl J) < j) :
    h.target J.val B.proposal < h.level x := by
  rw [← B.height_target,height,sc.2.2]
  exact Nat.add_lt_add_left new _

variable {R : Focus n m}

theorem exit_keys (busy : 0 < B.count (inl J)) (sc : h.scanned J j x)
    (new : B.count (inl J) < j) (permit : B.permits J x)
    (read : h.Readable J.val B.proposal y)
    (meet : h.Junction J.val (B.anchor J busy) x u)
    (factor : h.Factor u B.proposal (h.level x) R) (b : Bool) :
    h.TwoKeys J.val B.proposal (h.level x) y R (h.exposure J x b) := by
  have ok := permit busy
  rw [B.height_target] at ok
  exact h.packet_keys (h.peak J).1 B.lit.lit (B.head_visible busy) ok
    (B.later_exit sc new) (h.exit_packet sc b) read meet factor

noncomputable def shortExit (J : h.Peak) (j : ℕ) (x : Node n m) (b : Bool)
    (y : Node n m) (R : Focus n m) :=
  h.brief J.val B.proposal y R (h.stencil (h.exitAt J j x b))

theorem exit_version (run : Change.Lineage G.matrix s t h.code)
    (busy : 0 < B.count (inl J)) (sc : h.scanned J j x)
    (new : B.count (inl J) < j) (permit : B.permits J x)
    (read : h.Readable J.val B.proposal y)
    (meet : h.Junction J.val (B.anchor J busy) x u)
    (factor : h.Factor u B.proposal (h.level x) R) (b : Bool) :
    B.Version (h.exitAt J j x b) (some J) (B.shortExit J j x b y R) := by
  have keys := B.exit_keys busy sc new permit read meet factor b
  have pos := busy.trans new
  have gt : h.base J.val < h.age (h.exitAt J j x b) := by
    rw [h.exit_age sc pos]
    exact lt_trans (B.busy_used busy) keys.high
  apply B.make_version gt (B.offset_area _ _ pos _) (keys.within _)
  intro E v
  rw [h.exit_age sc pos] at v
  rw [B.offset_dot _ pos _ v.inside,h.exit_stencil run sc pos]
  exact keys.equation run B.lit v

end Bag
end GMP.Panels.FrozenChart
