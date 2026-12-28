import GMP.Local.Reserve

/-!
# Reading the direct term by a single input coordinate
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

noncomputable def edgePart (i f : ℕ) (C : SignalSpace n m) :=
  h.plain i (fun u => u + f = h.day i) C

theorem edge_value (v : h.InsideSignal i Q C) (f : ℕ) (x : Node n m) :
    h.majorPart (h.edgePart i f C) x =
      if x ∈ h.directSlots i Q f then C x else 0 := by
  rw [majorPart,edgePart,plain]
  by_cases here : x ∈ h.directSlots i Q f
  · obtain ⟨raw,cond⟩ := mem_filter.mp here
    obtain ⟨p,_,b,rfl⟩ := h.original_iff.mp raw
    rw [ite_eq_left here,ite_eq_left cond,ite_eq_left (by trivial)]
  rw [ite_eq_right here]
  split
  next valid =>
    split
    next cond =>
      by_contra ne
      have surf := (mem_inter.mp (v _ ne)).2
      rcases h.surface_iff.mp surf with u|d
      · exact here (mem_filter.mpr ⟨h.original_iff.mpr u,cond⟩)
      exact h.major_dummy d valid
    rfl
  rfl

theorem edge_blank (run : Change.Lineage G.matrix s t h.code) (z : Node n m)
    (w : h.Witness i Q) (high : h.target i Q < f) (v : h.Legal i Q f C) (low : h.LowAt i f C)
    (bare : ∀ x, x ∉ h.directSlots i Q f) : h.amount z (h.edgePart i f C) = 0 := by
  have off : h.majorPart (h.edgePart i f C) = 0 :=
    funext fun x => (h.edge_value v.inside _ x).trans (ite_eq_right (bare x))
  rw [h.amount_major (C := h.edgePart i f C) run z (h.plain_inside v.inside _) (h.plain_killed w high v low _)]
  rw [off,gauge,Matrix.mulVec_zero,dotProduct_zero]

theorem edge_single (run : Change.Lineage G.matrix s t h.code) (z : Node n m)
    (w : h.Witness i Q) (high : h.target i Q < f) (v : h.Legal i Q f C) (low : h.LowAt i f C)
    (upper : f ≤ h.day i) (mx : x ∈ h.directSlots i Q f) :
    h.amount z (h.edgePart i f C) = C x * h.gauge z (atom x) := by
  have eq : h.majorPart (h.edgePart i f C) = C x • atom x := by
    funext y
    rw [h.edge_value v.inside,Pi.smul_apply,smul_eq_mul,atom]
    by_cases e : x = y
    · subst y
      rw [ite_eq_left mx,ite_eq_left rfl,mul_one]
    have out : y ∉ h.directSlots i Q f := fun my => e ((h.single_slot w high upper mx).1 _ my).symm
    rw [ite_eq_right out,ite_eq_right e,mul_zero]
  rw [h.amount_major (C := h.edgePart i f C) run z (h.plain_inside v.inside _) (h.plain_killed w high v low _),eq,
    h.gauge_scale]

end GMP.Panels.FrozenChart
