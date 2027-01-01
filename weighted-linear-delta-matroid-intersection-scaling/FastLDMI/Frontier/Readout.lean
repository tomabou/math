import FastLDMI.Frontier.Regular

/-!
# The physical hub readout (V4)

A selected physical coordinate is read directly from the kernel.
For the others the readout is the indicated product, including the
column of the trial axis if present.
-/

open Matrix Finset Sum LDMI
open scoped Matrix symmDiff
namespace FastLDMI.Polar.Frontier
noncomputable section

variable {V U K : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U] [Field K]
    {A T R : Change V K} {P : Rep V K} {D J : Finset V} {E : Finset U}
    {a b i h : V} {u : U} {L W B M : Matrix V V K} {p q r : V → ℤ} {l : ℤ}
    {x y : H V → K} {t s : U → K}
variable {G G' : Grid V U K} {v w : V ⊕ U → K}

def readout (G : Grid V U K) (D : Finset V) (v : V ⊕ U → K) (j : V) :=
  if j ∈ D then v (inl j) else (G *ᵥ v) (inl j)

omit [DecidableEq U] in
theorem readout_eq (G : Grid V U K) (D : Finset V) (v : V ⊕ U → K) :
    readout G D v = mom (turn K D *ᵥ extract G v) := by
  ext j
  rw [turn_mv]
  by_cases h : j ∈ D <;> simp [mom,readout,changeAt,extract,h]

namespace Trial

variable (tr : Trial G E A D J h i)
include tr

omit [DecidableEq U] in
theorem read (u : Iso R) (t : Iso T) (p : Projects T M) (e : R * A = T * turn K D)
    (n : Null G (D.disjSum E) v) (d : v ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ (M⁻¹)ᵀ *ᵥ readout G D v =
      c • zBlock (straight (A * graph D 0) J * R⁻¹) i := by
  obtain ⟨c,nc,w⟩ := tr.nonzero_scale n d
  have j := quotient_row tr.plane tr.showAt tr.single u w
  rw [mulVec_mulVec,e,← mulVec_mulVec] at j
  have x := (null_extract n).2.map (turn K D)
  have a := turn_coord K D D
  rw [show D ∆ D = ∅ by simp] at a
  rw [p.dual t ((vertical_iff _).mp ((a.on_iff _).mpr x)),← readout_eq] at j
  exact ⟨c,nc,j⟩

omit [DecidableEq U] in
theorem rebuild {k : V} (g : Along p i r h l (straight (A * graph D 0) J)) (w : 0 ≤ l)
    (m : ModSlide q r R) (t : Iso T) (proj : Projects T M) (e : R * A = T * turn K D)
    (n : Null G (D.disjSum E) v) (d : v ≠ 0)
    (x : Pivots q ((M⁻¹)ᵀ *ᵥ readout G D v) k) :
    ModAlong q k r h l
      (basis (fan k (divided k ((M⁻¹)ᵀ *ᵥ readout G D v))) * R) := by
  obtain ⟨c,nc,y⟩ := tr.read m.iso t proj e n d
  rw [y,Pivots.scale nc] at x
  rw [y,divided_scale nc]
  apply ModSlide.hub g w (straight_graph tr.showAt tr.plane) m _ x
  unfold Sends
  rw [← Matrix.mul_assoc,e,Matrix.mul_assoc]
  have a := turn_coord K D D
  rw [show D ∆ D = ∅ by simp] at a
  have b : Sends (1 : Change V K) (turn K D * graph D 0) := by
    unfold Sends; rw [Matrix.one_mul]; exact a.symm
  have f := b.congr proj t
  rw [Matrix.mul_one] at f
  exact f

end Trial
end
end FastLDMI.Polar.Frontier
