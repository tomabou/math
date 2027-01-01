import FastLDMI.Polar.Orbit

/-!
# Leading plane and certified upper bound

Column weight budgets can be used without first computing an optimal
projection. When the budget is tight the leading plane is independent
of all choices, including the chosen column basis.
-/
open Matrix Finset
open scoped Matrix
namespace FastLDMI.Polar
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P X Y R : Rep V K} {J : Finset V} {q b : V → ℤ} {w : ℤ}

def faceAt (P : Rep V K) (q : V → ℤ) (J : Finset V) :=
  lead (price q) (scale q J) (norm P J)

structure BasisAt (P : Rep V K) (q : V → ℤ) (w : ℤ) (X : Rep V K) (b : V → ℤ) : Prop where
  same : Same P X
  sum : ∑ i, b i = w
  filt : Respects (price q) b X

structure Layer (P : Rep V K) (q : V → ℤ) (w : ℤ) (Y : Rep V K) : Prop where
  point : ∃ X b, BasisAt P q w X b ∧ Same (lead (price q) b X) Y
  plane : Plane Y

namespace BasisAt
variable (g : BasisAt P q w X b)
include g

theorem under : Under P q w := by
  intro J e
  rw [← g.sum]
  exact g.filt.bound _ ((g.same.test _).mp e)

theorem tight (e : Shows (lead (price q) b X) J) : score q J = w := by
  obtain ⟨σ,hσ⟩ := full_term (A := upper J (lead (price q) b X)) (IsUnit.ne_zero e)
  rw [score,← Equiv.sum_comp σ,← g.sum]
  exact sum_congr rfl fun i _ =>
    lead_weight (a := price q) (b := b) (A := X) (i := spot J (σ i)) (j := i) (hσ i)

theorem test (J : Finset V) :
    Shows (lead (price q) b X) J ↔ Shows P J ∧ score q J = w := by
  have u (z : score q J = w) : Shows (lead (price q) b X) J ↔ Shows P J := by
    have f : Respects (scale q J) b (upper J X) := g.filt.rows (spot J)
    have eq : ∑ i, scale q J i = ∑ i, b i := z.trans g.sum.symm
    rw [g.same.test J]
    change IsUnit (lead (scale q J) b (upper J X)).det ↔ _
    rw [f.det_lead eq]; rfl
  exact ⟨fun h => ⟨(u (g.tight h)).mp h,g.tight h⟩,fun h => (u h.2).mpr h.1⟩

theorem at_eq (e : Shows P J) (z : score q J = w) :
    norm (lead (price q) b X) J = faceAt P q J := by
  have f : Respects (scale q J) b (upper J X) := g.filt.rows (spot J)
  have eq : ∑ i, scale q J i = ∑ i, b i := z.trans g.sum.symm
  have t := (g.same.test J).mp e
  rw [faceAt,g.same.norm_eq e,norm,norm,g.filt.lead_mul (f.inv eq),f.lead_inv eq t]
  rfl

end BasisAt

namespace Layer
variable (h : Layer P q w Y)
include h

theorem under : Under P q w := by
  obtain ⟨_,_,g,_⟩ := h.point
  exact g.under

theorem test (J : Finset V) : Shows Y J ↔ Shows P J ∧ score q J = w := by
  obtain ⟨_,_,g,x⟩ := h.point
  rw [← x.test J,g.test]

theorem achieved : ∃ J, Peak P q J ∧ score q J = w := by
  obtain ⟨J,z⟩ := h.plane.chart
  obtain ⟨e,g⟩ := (h.test _).mp z
  exact ⟨J,⟨e,by rw [g]; exact h.under⟩,g⟩

theorem at_eq (e : Shows P J) (z : score q J = w) : norm Y J = faceAt P q J := by
  obtain ⟨_,_,g,x⟩ := h.point
  rw [← x.norm_eq ((g.test J).mpr ⟨e,z⟩),g.at_eq e z]

theorem unique (k : Layer P q w R) : Same Y R := by
  obtain ⟨J,t⟩ := h.plane.chart
  obtain ⟨e,z⟩ := (h.test _).mp t
  exact Same.of_norm_eq t ((k.test _).mpr ⟨e,z⟩)
    ((h.at_eq e z).trans (k.at_eq e z).symm)

theorem change (x : Same P X) (y : Same Y R) : Layer X q w R := by
  obtain ⟨C,b,g,t⟩ := h.point
  exact ⟨⟨C,b,⟨x.symm.trans g.same,g.sum,g.filt⟩,t.trans y⟩,y.plane h.plane⟩

end Layer
end
end FastLDMI.Polar
