import FastLDMI.TS2.Genuine.Panel

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global Global.Finder Global.Badge
noncomputable section
namespace Direct

open Genuine
variable {V U G W K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    [Fintype G] [DecidableEq G] {g : V → G} {h : Heads g} {k : V}
    {T : Table V K} {R : Table.Tables g K} {d : Finset V} {r f : V → K}
    {s : Shelf h K} {u : Record V K} {l : ℤ} {B : Matrix V V K}
    {p : ∀ i, s.Label i} {C : Change V K} {a : Arms.Allowed g}
    {pass : (∀ i, Ports h K i) → Prop}

def Open (s : Shelf h K) (R : Table.Tables g K) : Prop :=
  ∀ i, Genuine.Valid (h i) (R i) (s.item i) ∧ (s.item i).indices = univ

theorem detect (y : Board k u) (w : u.indices = univ) (n : r ≠ 0) :
    ∃ i : u.indices, (y.flag.arm i).reads r := by
  have surj : Function.Surjective u.vector.mulVec := by
    intro v
    obtain ⟨x,p⟩ := y.free v
    exact ⟨x,funext fun i => p i (by rw [w];exact mem_univ _)⟩
  have inj := Matrix.mulVec_injective_iff_isUnit.mpr (Matrix.mulVec_surjective_iff_isUnit.mp surj)
  by_contra! b
  apply n
  apply inj
  rw [Matrix.mulVec_zero]
  funext i
  have t : i ∈ u.indices := w.symm ▸ mem_univ i
  change u.vector i ⬝ᵥ r = 0
  rw [dotProduct_comm]
  exact not_ne_iff.mp (b ⟨i,t⟩)

end Direct

end
end FastLDMI.TS2
