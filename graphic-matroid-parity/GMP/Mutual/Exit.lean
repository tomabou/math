import GMP.Mutual.Combined
import GMP.Common.ScanSignal

/-!
# The formal and realized versions of an exit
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

variable {b : Bool}

theorem exit_signal (g : h.Group) (j : ℕ) (C : SignalSpace n m) :
    h.ordinarySignal (h.outlet g j C) = h.scale g j C := by
  change (if false then (0 : SignalSpace n m) else
    h.ports.vector (inr (inl (g,j-1,C)))) = _
  exact h.scale_apply g j C

theorem gate_scan (sc : h.scanned J j x) (live : 0 < j)
    (nz : h.projected J.val (h.active J.val x) z ≠ 0) : h.gate (inl J) j z := by
  have count : h.lengths (h.active J.val x) (inl J) = j := by
    have eq := (h.level_of_scan sc).trans sc.2.2
    unfold target at eq
    rw [h.peak_length]
    exact Nat.add_left_cancel eq
  have ok := h.last_allowed (Q := h.active J.val x) (u := inl J)
    (count.symm ▸ live) (x := z) nz 0
  rw [count] at ok
  exact ok

noncomputable def exitAt (J : h.Peak) (j : ℕ) (x : Node n m) (b : Bool) :=
  h.outlet (.inl J) j (h.encoding (.inl J) (some x) b)

noncomputable def exposure (J : h.Peak) (x : Node n m) (b : Bool) : SignalSpace n m :=
  if b then (h.visible J.val (h.active J.val x)).coeff else h.unitBasis x

theorem exit_packet (sc : h.scanned J j x) (b : Bool) : h.Packet J.val x (h.exposure J x b) := by
  cases b
  · change h.Packet J.val x (h.unitBasis x)
    have same := h.basis_ok.share x
    exact ⟨sc.1,fun w nz => (same w nz).level.symm,
      fun w nz => ((same w nz).scanned sc).1,
      fun i hi _ w nz => ((same w nz).member i hi).symm⟩
  exact h.visible_packet (h.peak J).1 (h.source_weight sc)

theorem exit_stencil (run : Change.Lineage G.matrix s t h.code) (sc : h.scanned J j x)
    (live : 0 < j) (b : Bool) :
    h.stencil (h.exitAt J j x b) = h.coefficients (h.exposure J x b) := by
  rw [stencil,exitAt,h.exit_signal]
  cases b
  · change h.coefficients (h.scale (inl J) j (h.unitBasis x)) =
      h.coefficients (h.unitBasis x)
    rw [h.scale_basis sc live]
  · change h.coefficients (h.scale (inl J) j (h.projected J.val (h.active J.val x))) =
      h.coefficients (h.visible J.val (h.active J.val x)).coeff
    rw [h.visible_coefficients run]
    have eq : h.scale (inl J) j (h.projected J.val (h.active J.val x)) =
        h.projected J.val (h.active J.val x) := by
      funext z
      change (if h.gate _ _ _ then h.projected _ _ _ else 0) = _
      split
      · rfl
      next off => exact (not_not.mp (mt (h.gate_scan sc live) off)).symm
    rw [eq]
    rfl

theorem exit_age (sc : h.scanned J j x) (live : 0 < j) (b : Bool) :
    h.age (h.exitAt J j x b) = h.level x := by
  rw [exitAt,h.age_out live,altitude,h.peak_birth,sc.2.2]

end GMP.Panels.FrozenChart
