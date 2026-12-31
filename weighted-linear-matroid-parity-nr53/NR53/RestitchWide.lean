import NR53.RestitchPriority

/-! Certify the single counter comparison even after a change of coordinates. Every marked axis has exactly one index in the extracted file. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Restitch
open Matrix Finset Skew Wedge Front Phys Refill Packing
variable {F : Type} [Field F] [DecidableEq F] {n p o r m : ℕ}
  {x : Refill.File F} {i j : Fin n} {tip : Mem ℕ}
  {ι : Type*} {T : ι → ℝ}

theorem two_more {mask : Mem Bool} {ids : Ids} {f : Fin n → Fin m} {X : Set (Fin n)}
    (t : Lists mask m ids) (inj : Function.Injective f)
    (hit : ∀ i, mask (f i).val = true ↔ i ∈ X)
    (all : ∀ k : Fin m, mask k.val = true → ∃ i, f i = k)
    (pin : j ∈ X) :
    2 < ids.1 ↔ IndexStack.wide j X := by
  constructor
  · intro u
    have g (k : ℕ) (b : k < ids.1) : ∃ i ∈ X, (f i).val = ids.2 k := by
      obtain ⟨r,y⟩ := t.valid k b
      obtain ⟨i,w⟩ := all ⟨_,r⟩ y
      exact ⟨i,(hit _).mp (by rw [w];exact y),congrArg Fin.val w⟩
    obtain ⟨a,p,x⟩ := g 0 (by omega)
    obtain ⟨b,q,y⟩ := g 1 (by omega)
    obtain ⟨c,r,z⟩ := g 2 u
    have ab : a ≠ b := by
      rintro rfl
      exact (show 0 ≠ 1 by decide) (t.inject 0 (by omega) 1 (by omega) (x.symm.trans y))
    have ac : a ≠ c := by
      rintro rfl
      exact (show 0 ≠ 2 by decide) (t.inject 0 (by omega) 2 u (x.symm.trans z))
    have bc : b ≠ c := by
      rintro rfl
      exact (show 1 ≠ 2 by decide) (t.inject 1 (by omega) 2 u (y.symm.trans z))
    by_cases s : a = j
    · exact ⟨b,c,q,r,ab.symm.trans_eq s,ac.symm.trans_eq s,bc⟩
    by_cases v : b = j
    · exact ⟨a,c,p,r,s,bc.symm.trans_eq v,ac⟩
    exact ⟨a,b,p,q,s,v,ab⟩
  rintro ⟨a,b,p,q,s,v,d⟩
  obtain ⟨r,t₀,h⟩ := t.all _ (f j).isLt ((hit _).mpr pin)
  obtain ⟨x,t₁,y⟩ := t.all _ (f a).isLt ((hit _).mpr p)
  obtain ⟨z,t₂,w⟩ := t.all _ (f b).isLt ((hit _).mpr q)
  have m : x ≠ z := by rintro rfl;exact d (inj (Fin.ext (y.symm.trans w)))
  have l : x ≠ r := by rintro rfl;exact s (inj (Fin.ext (y.symm.trans h)))
  have k : z ≠ r := by rintro rfl;exact v (inj (Fin.ext (w.symm.trans h)))
  omega

end NR53.Branched.Restitch
