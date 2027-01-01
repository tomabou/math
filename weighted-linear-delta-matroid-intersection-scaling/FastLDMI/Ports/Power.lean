import FastLDMI.Ports.Restriction
import FastLDMI.Scan.Grade

/-!
# The block of a completed scan has all internal responses

A nonzero row vanishing at the new hub cannot annihilate all stamped
columns. The induced subproblem is obtained by actual restriction of
the matrix and the old hub map.
-/
open Matrix Finset LDMI FastLDMI.Star
open scoped Matrix
namespace FastLDMI.Polar
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]

def Power (m : V → V) (B : Matrix V V K) (h : V) (f : V → K) :=
  ∀ r : V → K, r ≠ 0 → r h = 0 → Pass m B f r

end FastLDMI.Polar

namespace FastLDMI.Scan.State.Closed
open Polar Polar.Bundle
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {D : Data V K} {s : State V K} {i : V}
    (a : Proper D) (h : s.Closed a.model)
include h

theorem power (x : s.mode i = .full) (p : s.tag i = i)
    (m : Part s.tag i → Part s.tag i) (u : ∀ j, (m j).val = D.hub j.val) :
    Power m (D.B.submatrix Subtype.val Subtype.val)
      (⟨i,p⟩ : Part s.tag i) (atV s.tag i (s.label D)) := by
  intro r n z
  let R := loneV s.tag i r
  have out (j) (d : s.tag j ≠ i) : R j = 0 := dif_neg d
  have hit : s.detects R := by
    by_contra bad
    have t : s.Silent (RingHom.id K) R := by
      intro j b
      change R ⬝ᵥ s.vector j = 0
      rw [vector_dot]
      by_contra y
      exact bad ⟨j,b,y⟩
    have e : R i = 0 := by
      rw [show R i = r ⟨i,p⟩ from dif_pos p,z]
    have w : R = 0 := by
      ext j
      by_cases f : s.tag j = i
      · have g := h.prop_at t ((has_tag (f.trans p.symm)).1.trans x)
        rw [f,e,zero_mul] at g; exact g
      exact out _ f
    exact n (by rw [← atV_lone s.tag i r,show loneV s.tag i r = 0 from w,atV_zero])
  have y := (h.detects_iff a R).mp hit
  have k : h.valid.frame.cut i R = R := by
    ext j
    change (if s.tag j = s.tag i then R j else 0) = _
    rw [p]; split; rfl; exact (out _ (by assumption)).symm
  have f := (h.internal_iff a x R).mpr (by rw [k]; exact y)
  have q := Port.restrict (m := D.hub) h.valid.shape.star u (f :=
      h.valid.frame.cut i (s.label D)) (r := R) (B := h.valid.frame.inside D.B)
      (fun j d => ⟨if_neg (fun y => d (y.trans p)),out _ d,fun k g =>
        if_neg (fun y => d (y.1.symm.trans g))⟩) f
  have w : atV s.tag i (h.valid.frame.cut i (s.label D)) = atV s.tag i (s.label D) :=
    funext fun j => if_pos (j.property.trans p.symm)
  have v : (h.valid.frame.inside D.B).submatrix
      (Subtype.val : Part s.tag i → V) (Subtype.val : Part s.tag i → V) =
      D.B.submatrix Subtype.val Subtype.val :=
    Matrix.ext fun j k => if_pos ⟨k.property.trans j.property.symm,
      (has_tag (j.property.trans p.symm)).1.trans x⟩
  rw [v,w,show atV s.tag i R = r from atV_lone ..] at q
  exact q

theorem ready_price {q : V → ℤ} {c : ℤ} (w : Priced D q c) (grade : s.Graded q c)
    (x : s.mode i = .full) (p : s.tag i = i) :
    Ready (atV s.tag i q) (⟨i,p⟩ : Part s.tag i) (atV s.tag i (s.label D)) ∧
      exactRow (atV s.tag i q) (⟨i,p⟩ : Part s.tag i) (atV s.tag i (s.label D)) =
        atV s.tag i (s.label D) := by
  have mono (j : Part s.tag i) (m : s.label D j.val ≠ 0) : q i = q j.val :=
    (congrArg q j.property).symm.trans (grade.normal w h.valid m)
  constructor
  · exact ⟨by simpa [atV] using (show s.label D i = 1 from p ▸ h.valid.label_one x),
       fun j t => (mono j t).le⟩
  · ext j; rw [exactRow]
    split; rfl
    rename_i ne
    exact Eq.symm (by by_contra z; exact ne (mono j z))

end FastLDMI.Scan.State.Closed
