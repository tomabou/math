import FastLDMI.Polar.Isometry

/-!
# Transport of the price bound and leading plane
-/
open Matrix Finset
open scoped Matrix
namespace FastLDMI.Polar
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {A B : Change V K} {q r s : V → ℤ} {P X Y : Rep V K} {w : ℤ}

structure Preserves (q r : V → ℤ) (A : Change V K) : Prop extends Iso A where
  filtered : Respects (price q) (price r) A

namespace Preserves

theorem one (q : V → ℤ) : Preserves q q (1 : Change V K) := ⟨Iso.one,Respects.one _⟩

theorem mul (g : Preserves q r A) (h : Preserves r s B) : Preserves q s (A * B) :=
  ⟨g.toIso.mul h.toIso,g.filtered.mul h.filtered⟩

theorem inv (g : Preserves q r A) : Preserves r q A⁻¹ :=
  ⟨g.toIso.inv,g.filtered.inv (by rw [price_sum,price_sum])⟩

theorem leading (g : Preserves q r A) :
    Preserves q r (lead (price q) (price r) A) :=
  ⟨g.toIso.leading g.filtered,Respects.eq_part ..⟩

theorem left {C : Change V K} (h : Preserves q s C) (g : Preserves r s B)
    (e : A * B = C) : Preserves q r A := by
  subst C
  have x := h.mul g.inv
  rwa [Matrix.mul_assoc,mul_nonsing_inv _ g.unit,Matrix.mul_one] at x

theorem right {C : Change V K} (h : Preserves q s C) (g : Preserves q r A)
    (e : A * B = C) : Preserves r s B := by
  subst C
  have x := g.inv.mul h
  rwa [← Matrix.mul_assoc,nonsing_inv_mul _ g.unit,Matrix.one_mul] at x

end Preserves

theorem Layer.map (h : Layer P r w Y) (g : Preserves q r A) :
    Layer (A*P) q w (lead (price q) (price r) A * Y) := by
  obtain ⟨C,b,e,t⟩ := h.point
  refine ⟨⟨A*C,b,⟨e.same.map A,e.sum,g.filtered.mul e.filt⟩,?_⟩,
    g.leading.toIso.map h.plane⟩
  rw [g.filtered.lead_mul e.filt]
  exact t.map _

theorem Under.map (h : Under P r w) (p : Plane P) (g : Preserves q r A) :
    Under (A*P) q w := by
  obtain ⟨J,e⟩ := p.peak r
  have l := ((e.layer p).map g).under
  exact fun i x => (l i x).trans (h J e.showAt)

theorem Preserves.under_iff (g : Preserves q r A) (p : Plane P) :
    Under (A*P) q w ↔ Under P r w := by
  refine ⟨fun h => ?_,fun h => h.map p g⟩
  have x := h.map (g.toIso.map p) g.inv
  rwa [← Matrix.mul_assoc,nonsing_inv_mul _ g.unit,Matrix.one_mul] at x

theorem Layer.move (h : Layer P r w Y) (g : Preserves q r A) (u : Same (A*P) X) :
    Layer X q w (lead (price q) (price r) A * Y) :=
  (h.map g).change u (Same.refl _)

end
end FastLDMI.Polar
