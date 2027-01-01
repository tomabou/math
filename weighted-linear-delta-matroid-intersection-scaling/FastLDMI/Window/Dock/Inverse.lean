import FastLDMI.Window.Dock.Ice

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Gliding
open Polar Arbor Motion
noncomputable section
namespace Dock
open Tier (Book Bin Cache)
open Tier.Sectional (Closed)
open Conform Canopy Patch Transit
open MM (Result)
open Arms.Dag (steps)

open Distance Numeric Numeric.Dispatch Ferry
variable {T V W K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq W]
  {B : Numeric.Tree T W} {D : MatrixD V W} {w : W}
  {Q : Arbor.Input V K} {P : Book V K} {Y : Bin V K}
  {s t : Finset V} {x y z : Store V K} {M H : Polar.Change V K}
  {X A L : Matrix V V K} {v : Axis V} {i j k : V}
  {u l c θ : ℤ} {n d N κ : ℕ} {R : V → Prop}
  {F : Decision V K} {β : MM.Bank} {ε γ : ℝ}

variable {E : Type} {g : V → E} {a : E → E → ℤ}

theorem mirror_back (p : Reshape P Y R x y A) (b : Placed g a x.toBed)
    (h : A⁻¹ i j ≠ 0) :
    g i = g j ∧ x.q i ≤ y.q j :=
  ⟨by rw [←b.fixed i,p.mirror.aligned.inverse h,b.fixed],p.mirror.compatible.inv.filt h⟩

theorem step_back (p : Step P Y R t c θ x M F)
    (b : Placed g a x.toBed) (z₀ : ∀ i j, g i ≠ g j → 0 < a (g i) (g j))
    (h : (Tier.combined P.mate x F 1)⁻¹ i j ≠ 0) :
    g i = g j ∧ x.q i ≤ (move P.mate x F 1).q j + 1 ∧
      ((move P.mate x F 1).q j < x.q i → ∃ k ∈ t, g k = g i) := by
  have d := scope p b z₀
  have m := p.motion
  rw [Tier.combined,Matrix.mul_inv_rev,m.consistent.inv,m.pending.undo_ok.inv,
    Matrix.mul_apply] at h
  obtain ⟨k,_,s⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨u,v⟩ := mul_ne_zero_iff.mp s
  have o : rename x F k = rename x F j := m.pending.undo_ok.localBack v
  have k₁ : F.group k = F.group j := by rw [←m.rename_group k,o,m.rename_group]
  have k₂ : g i = g k := by rw [←d.group i,m.consistent.localBack u,d.group]
  have k₃ : g k = g j := by rw [←d.group k,k₁,d.group]
  have k₄ : F.next x.m x.q 1 k ≤ (move P.mate x F 1).q j := m.pending.allowed v
  have k₅ := p.valid.graded.entry u
  refine ⟨k₂.trans k₃,?_,?_⟩
  · rw [Decision.next,one_mul] at k₄
    rcases F.options x.m k with a|a|a <;> omega
  intro e
  have e₁ : F.mode k ≠ .off := by
    intro r
    rw [Decision.next,(F.step_zero x.m k).mpr r,mul_zero,add_zero] at k₄
    omega
  rw [k₂]
  exact d.live e₁

theorem link {A X : Matrix V V K} (p : (A * X)⁻¹ i j ≠ 0) :
    ∃ k, X⁻¹ i k ≠ 0 ∧ A⁻¹ k j ≠ 0 := by
  rw [Matrix.mul_inv_rev,Matrix.mul_apply] at p
  obtain ⟨k,_,s⟩ := exists_ne_zero_of_sum_ne_zero p
  exact ⟨k,mul_ne_zero_iff.mp s⟩

end Dock

end
end FastLDMI.Gliding
