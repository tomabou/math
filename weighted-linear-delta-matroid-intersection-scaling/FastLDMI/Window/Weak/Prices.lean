import FastLDMI.Window.Weak.Congruence

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Motion Tier
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {n m b κ : ℕ} {θ c : ℤ} {x y : Store V K} {P : Book V K} {Y : Bin V K}
  {L M : Polar.Change V K} {t : Finset V} {g : V → V} {A : Matrix V V K}

namespace Weak
open Patch Conform Tier.Sectional Total
variable {z : Store V K} {i j h : V} {W : Polar.Change V K}
  {B X : Matrix V V K} {R : V → Prop} {D : Decision V K}
  {u : ℤ} {s : Scan.State (Polar.H V) K} {a d N : ℕ} {F : Finset V}
  {v : Axis V} {β : MM.Bank} {ε γ : ℝ}
variable (w : Tier.Move P Y x L D u θ)
include w

theorem forward :
    Respects (move P.mate x D u).q (fun i => x.q i+u) (Tier.combined P.mate x D u) := by
  have a := w.pending.allowed.inv rfl
  rw [←w.pending.undo_ok.inv,nonsing_inv_nonsing_inv _ w.pending.undo_ok.unit] at a
  apply a.mul
  obtain ⟨_,_,p⟩ := w.plan
  intro i j h
  have q := (p.graded.compatible p.shape).filt h
  change x.q i + u*D.step x.m i ≤ x.q j + u
  have g := w.time.positive
  rcases D.options x.m i with t|t|t <;> rw [t] <;> simp only [mul_zero,mul_one,mul_neg] <;> omega

theorem backward :
    Respects x.q (fun i => (move P.mate x D u).q i+u) (Tier.combined P.mate x D u)⁻¹ := by
  rw [Tier.combined,Matrix.mul_inv_rev,w.consistent.inv,w.pending.undo_ok.inv]
  obtain ⟨_,_,p⟩ := w.plan
  refine Respects.mul (b:=fun i => (stage P.mate x D u).q i+u) ?_
    (fun i j h => add_le_add_left (w.pending.allowed h) _)
  intro i j h
  have q := p.graded.entry h
  change x.q i ≤ x.q j + u*D.step x.m j + u
  have g := w.time.positive
  rcases D.options x.m j with t|t|t <;> rw [t] <;> simp only [mul_zero,mul_one,mul_neg] <;> omega

theorem fixedPrice (a : D.mode i = .off) : (move P.mate x D u).q i = x.q i := by
  change x.q i + u*D.step x.m i = _
  rw [(D.step_zero _ _).mpr a,mul_zero,add_zero]

end Weak

end
end FastLDMI.Gliding
