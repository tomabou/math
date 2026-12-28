import GMP.Mutual.Small

/-!
# Closing the exit cases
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

theorem empty_symbol (J : h.Peak) (j : ℕ) (b : Bool) (pos : 0 < j) :
    B.SparseVersion (h.outlet (inl J) j (h.encoding (inl J) none b)) none 0 := by
  have nil : h.encoding (inl J) none b = 0 := by cases b <;> rfl
  rw [nil]
  apply B.zero_version
  funext x
  have step : j-1+1=j := Nat.sub_add_cancel pos
  have eq : h.stencil (h.outlet (inl J) j 0) = 0 := by
    funext u
    rw [stencil,h.exit_signal,map_zero]
    simp [coefficients]
  simp only [outlet,offset,step]
  change (if x ∈ B.localPositions J then
    ∑ v, h.stencil (h.outlet (inl J) j 0) v * h.K0 v x else 0) = 0
  simp [eq]

theorem exit_permitted (sc : h.scanned J j x) (b : Bool) :
    B.OpenProbe (h.exitAt J j x b) ↔ B.permits J x := by
  change (∀ z, h.encoding (inl J) (some x) b z ≠ 0 → ¬h.isTip z → B.permits J z) ↔ _
  obtain ⟨nz,nt⟩ := h.visible_iff.mp (h.source_weight sc)
  cases b
  · change (∀ z, h.unitBasis x z ≠ 0 → ¬h.isTip z → B.permits J z) ↔ _
    exact ⟨fun all => all x (by rw [h.basis_ok.one]; exact one_ne_zero) nt,
      fun p z nz _ used => (h.basis_ok.share x z nz).allowed (p used)⟩
  change (∀ z, h.projected J.val (h.active J.val x) z ≠ 0 → ¬h.isTip z → B.permits J z) ↔ _
  exact ⟨fun all => all x nz nt,fun p _ ne free =>
    B.permits_support p sc (h.visible_iff.mpr ⟨ne,free⟩)⟩

theorem sparse_exit (run : Change.Lineage G.matrix s t h.code)
    (busy : 0 < B.count (inl J)) (sc : h.scanned J j x)
    (new : B.count (inl J) < j) (permit : B.permits J x) (b : Bool) :
    ∃ X, B.SparseVersion (h.exitAt J j x b) (some J) X := by
  obtain ⟨y,read⟩ := h.readable_exists (h.peak J).1 B.lit (B.busy_used busy)
  have mem := (mem_inter.mp (B.anchor_mem busy)).1
  obtain ⟨u,meet⟩ := h.junction_exists (h.peak J).1 mem sc.1
  obtain ⟨R,fact⟩ := h.factor_exists B.lit u (h.level x)
  have keys := B.exit_keys busy sc new permit read meet fact b
  exact ⟨_,B.exit_version run busy sc new permit read meet fact b,.inr rfl,
    keys.two (h.stencil (h.exitAt J j x b))⟩

end Bag
end GMP.Panels.FrozenChart
