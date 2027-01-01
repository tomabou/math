import FastLDMI.Tier.Target.Requests

/-! # Witnesses for nonzero readings before and after transport -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Target
open Polar Bundle Arbor Motion Port Sectional Gliding.Weak Weak WeakPrice RestorePrice
noncomputable section
variable {V U W K : Type} [DecidableEq V] [Fintype V] [Field K]
    [DecidableEq W] [Fintype W] [DecidableEq U] [Fintype U]
    {P Q : Book V K} {Y Z : Bin V K} {L M N : Polar.Change V K}
    {X A B : Matrix V V K} {x y : Store V K} {c d : V → Prop} {h i j : V}
    {q p : V → ℤ} {e : U → V} {C D J : Finset V}
    {m n a b : ℕ}


variable {δ : ℤ} {t r : Finset V} {g : V → V} {alg : Algorithm V K} {κ : ℕ}

variable {R : Matrix V V K}

variable {σ τ : V → V}

variable {F G E : Matrix V V K}

variable {w l : ℤ} {k : V → V}

variable {g₁ g₂ : V → V} {q₁ q₂ : V → ℤ}

variable {X₀ X₁ : Matrix V V K}

variable {u₀ u₁ u₂ : Point V K}

variable {ξ : Base V K} {w₀ w₁ w₂ : Tiny.Work V K}

variable {v : Axis V}

variable {s : ℕ} {α β : RestorePrice.Jobs V K} {ρ : RestorePrice.Move V}



variable {η : Words V} {D₀ D₁ D₂ : List (V × V)} {σ₀ : Slots V}


theorem before_nonzero (z : Sound ξ s α) (v : Zone ξ m δ α.key w₀ M A)
    (a : ξ.mate i ≠ i) (n : ((α.tip i).A * A⁻¹) j i ≠ 0) :
    Required ξ α (α.key i) j := by
  rw [Matrix.mul_apply] at n
  obtain ⟨k,_,h⟩ := exists_ne_zero_of_sum_ne_zero n
  obtain ⟨t,r⟩ := mul_ne_zero_iff.mp h
  have e := v.sweep.groups.inverse r
  have y := real_group z.clean a e.symm
  have b := Track.fixed (z.path i)
  have d : ξ.mate j ≠ j := by
    intro u
    have f : j = k := by simpa [b.row j u,Matrix.one_apply] using t
    exact y (f ▸ u)
  exact ⟨d,k,e,y,by rw [z.constant e]; exact t⟩

theorem Frame.current (f : Frame ξ α η) (z : Sound ξ s α)
    (v : Zone ξ m δ α.key w₀ M A) (a : ξ.mate i ≠ i) (d : ξ.mate j ≠ j) :
    w₀.extra (η.row (α.key i) j) i = ((α.tip i).A*A⁻¹) j i := by
  rw [v.extra]
  refine sum_congr rfl fun h _ => ?_
  dsimp only
  by_cases r : A⁻¹ h i = 0
  · rw [r,mul_zero,mul_zero]
  have e := v.sweep.groups.inverse r
  have t := f.rows h j (real_group z.clean a e.symm) d
  rw [e,z.constant e] at t
  rw [t]
end
end FastLDMI.Tier.Target
