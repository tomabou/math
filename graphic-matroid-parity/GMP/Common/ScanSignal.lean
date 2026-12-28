import GMP.Common.Cursor

/-!
# Grade and side restrictions preserve the whole new column
-/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u f : ℕ} {y z : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}

open Sum
open scoped Classical Matrix

variable {C E : SignalSpace n m}
  {V : Node n m → SignalSpace n m} {J K : h.Peak} {p : h.Loose} {g : h.Group}

open GMP.Trail GMP.Search.Names
variable {L : Library} {a₁ b₁ : Node n m} {r w : Row n m} {d : ℕ}

theorem open_scan (sc : h.scanned J j x) (live : 0 < j) : h.gate (inl J) j x := by
  have count : h.lengths (h.active J.val x) (inl J) = j := by
    have eq := (h.level_of_scan sc).trans sc.2.2
    unfold target at eq
    rw [h.peak_length]
    exact Nat.add_left_cancel eq
  have g := h.last_allowed (Q := h.active J.val x) (u := inl J)
    (count.symm ▸ live) (x := x) (h.visible_iff.mp (h.source_weight sc)).1 0
  rw [count] at g
  exact g

theorem scale_basis (sc : h.scanned J j x) (live : 0 < j) :
    h.scale (inl J) j (h.unitBasis x) = h.unitBasis x := by
  funext z
  change (if h.gate _ _ _ then h.unitBasis x z else 0) = _
  split
  · rfl
  next off =>
    symm
    by_contra nz
    exact off (h.open_scan ((h.basis_ok.share x z nz).scanned sc) live)

theorem switch_stencil (sc : h.scanned J j x) (live : 0 < j) :
    h.stencil (h.outlet (.inl J) j (h.unitBasis x)) = h.coefficients (h.unitBasis x) := by
  have signal : h.ordinarySignal (h.outlet (.inl J) j (h.unitBasis x)) =
      h.scale (inl J) j (h.unitBasis x) := by
    exact h.scale_apply _ _ _
  rw [stencil,signal,h.scale_basis sc live]

end GMP.Panels.FrozenChart
