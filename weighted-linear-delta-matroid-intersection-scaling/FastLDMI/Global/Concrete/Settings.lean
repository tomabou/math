import FastLDMI.Global.Concrete.Build

/-! # Specialization at the two fixed search routines -/

open Matrix Finset LDMI Sum
namespace FastLDMI.Global.Concrete
open Finder Blocking.Tree
noncomputable section

set_option synthInstance.maxSize 2200

open Blocking.Tree.BandInput.Swift (Reader Available)

/-- The witness consists only of a finite tuple and a proof. The
`Reader` and `Code` are fixed by the outer algorithm. -/
abbrev Settings (ω : Reader) (p : TS2.Plant.Code) (v : p.Valid) :=
  { x : Parameters // (x.fill ω p v).Valid }

def compiled {ω : Reader} {p : TS2.Plant.Code} {v : p.Valid}
    (x : Settings ω p v) : Program :=
  (x.val.fill ω p v).program x.property

theorem optimizes (ω : Reader) (sw : Available ω)
    (p : TS2.Plant.Code) (v : p.Valid) {ε : ℝ} (h : 0 < ε) :
    ∃ x : Settings ω p v, (compiled x).PhysicallyOptimizes ε := by
  obtain ⟨s,⟨k,t⟩,⟨r,j⟩,w⟩ := Spiral.exists_program_for (weighted p v) (ordinary sw) h
  let x : Parameters := ⟨s.degree,s.threshold,s.plan.q.kernels,s.plan.menu,r,k⟩
  have e : x.fill ω p v = hardware s := by
    unfold hardware
    rw [t,j]
    rfl
  refine ⟨⟨x,s,e⟩,?_⟩
  change ((x.fill ω p v).program ⟨s,e⟩).PhysicallyOptimizes ε
  have refin (a : Hardware) (u : a = hardware s) :
      (a.program ⟨s,u⟩).PhysicallyOptimizes ε := by
    subst a
    exact (valid_optimizes s ε).mpr w
  exact refin _ e

end
end FastLDMI.Global.Concrete
