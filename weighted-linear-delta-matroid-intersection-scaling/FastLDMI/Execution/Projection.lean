import FastLDMI.Execution.Operational

/-! # Exact projection and uniqueness of an operational run -/

open LDMI
namespace FastLDMI.Operational
open Global Steps Envelope Reduction.Physical
noncomputable section

set_option synthInstance.maxSize 2500
set_option maxRecDepth 3500
set_option maxHeartbeats 300000

variable {K : Type} [Field K] {z : K → Bool} {n x y : ℕ}
variable {P : Program} {test : ZeroOracle z} {J : IntegerInput n x y K}

theorem physical_iff (P : Program) (test : ZeroOracle z) (h : IsSkew J)
    (s : LDMI.Result n x y) (t : ℕ) :
    P.Physical test J s t ↔ ∃ l, run P test J s l ∧ t = l.cost := by
  letI := test.equality
  rw [physical_number_iff,numberPhysical_iff]
  constructor
  · rintro ⟨p,e,w⟩
    obtain ⟨l,r,rfl⟩ := (Whole.outer_iff (numberPages P K n x y) h s p).mpr e
    exact ⟨⟨(install P K n x y).events,l⟩,⟨rfl,r⟩,w⟩
  · rintro ⟨⟨a,l⟩,⟨u,r⟩,e⟩
    change a = _ at u
    subst a
    exact ⟨_,(Whole.outer_iff (numberPages P K n x y) h s _).mp ⟨l,r,rfl⟩,e⟩

theorem single (d : P.Fixed)
    {s r : LDMI.Result n x y} {i j : Record P test n x y}
    (a : run P test J s i) (b : run P test J r j) : s = r ∧ i = j := by
  letI := test.equality
  have f : (calls (numberPages P K n x y)).Deterministic := by
    rw [numberPages_eq]
    exact d K n x y
  obtain ⟨u,v⟩ := Whole.outer_single (numberPages P K n x y) f a.2 b.2
  refine ⟨u,?_⟩
  cases i
  cases j
  rw [Transcript.mk.injEq]
  exact ⟨a.1.trans b.1.symm,v⟩

end
end FastLDMI.Operational

