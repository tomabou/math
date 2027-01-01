import FastLDMI.Tier.Target.Basis
import FastLDMI.Tier.Target.Seats

/-! # Seated rows in a common active owner -/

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


structure Batch (ξ : Base V K) (s : ℕ) (α : RestorePrice.Jobs V K) (η : Words V)
    (D : List (V × V)) (u : Slots V) : Prop where
  sound : Sound ξ s α
  frame : Frame ξ α η
  complete : Whole ξ α D
  load : Loaded ξ.mate D u

namespace Batch
variable (b₀ : Batch ξ s α η D₀ σ₀)
include b₀

theorem real (r : σ₀ i = some (α.key h,j)) : ξ.mate h ≠ h := by
  have e := (b₀.complete.consume b₀.load r).real b₀.sound.clean
  intro a
  rw [b₀.sound.clean.1 _ a] at e
  exact e a

theorem price (r : σ₀ i = some (α.key h,j)) :
    due η σ₀ i = -(α.tip h).q j := by
  rw [due_yes r,b₀.frame.costs h j (b₀.real r) (b₀.complete.consume b₀.load r).axis]

theorem value (v : Zone ξ m δ α.key w₀ M A) (r : σ₀ i = some (α.key h,j)) :
    forms η α.key σ₀ w₀.extra i h = ((α.tip h).A*A⁻¹) j h := by
  rw [forms_yes r rfl]
  exact b₀.frame.current b₀.sound v (b₀.real r) (b₀.complete.consume b₀.load r).axis

theorem valid (v : Zone ξ m δ α.key w₀ M A) (d : Paid ξ α w₀ A b) :
    Test w₀.output ξ.mate (stamp α.key σ₀) (due η σ₀) (forms η α.key σ₀ w₀.extra) b := by
  refine ⟨?_,?_,?_⟩
  · intro i j n
    obtain ⟨u,r⟩ := forms_need n
    exact ⟨(b₀.load.slots r).1,b₀.real r⟩
  · intro i j n
    obtain ⟨u,r⟩ := forms_need n
    rw [stamp_yes r,←b₀.load.shared α.key _ (b₀.real r)]
  intro i j n
  obtain ⟨u,r⟩ := forms_need n
  rw [b₀.price r]
  rw [b₀.value v r] at n
  have h := d _ (b₀.real r) _ n
  omega

theorem apart (r : ξ.mate i = i) (d : σ₀ i = none)
    (e : stamp α.key σ₀ j = stamp α.key σ₀ i) : i = j := by
  rw [stamp_no d,b₀.sound.clean.1 _ r] at e
  cases a : σ₀ j with
  | none => rw [stamp_no a] at e; exact (b₀.sound.clean.2 i r j (e.trans (b₀.sound.clean.1 _ r).symm)).symm
  | some x =>
    obtain ⟨h,l⟩ := x
    rw [stamp_yes a] at e
    exact ((b₀.complete.consume b₀.load a).real b₀.sound.clean (by rw [e]; exact r)).elim

theorem present (d : PairAt ξ.mate i j) (e : stamp α.key σ₀ i = stamp α.key σ₀ j) :
    ∃ h, ξ.mate h ≠ h ∧ stamp α.key σ₀ i = α.key h := by
  cases r : σ₀ i with
  | none => exact (d.diff (b₀.apart d.first r e.symm)).elim
  | some x =>
    obtain ⟨h,l⟩ := x
    obtain ⟨k,a,b⟩ := (b₀.complete.consume b₀.load r).witness
    exact ⟨k,b,(stamp_yes r _).trans a.symm⟩

end Batch
end
end FastLDMI.Tier.Target
