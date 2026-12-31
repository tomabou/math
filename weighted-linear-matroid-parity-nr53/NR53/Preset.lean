import NR53.GateStep
import NR53.Raise

/-! For a prescribed move of size at most M use the shifted signed
dictionary at time zero. Its gate fees then reach 4M at time 2M. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ordinary
open Finset Matrix Module Skew
variable {F : Type} [Field F] {r p : ℕ} {A : Mat F r p}
  {J K : Selection p} {S T : Selection r} {e : LocalAxes J S ≃ Fin r}
open Wedge Skew.Hubs
variable {e₀ : ℕ} {L : Prices r e₀} {w : Fin p → ℤ} {Q : Finset (Name p S)}

open Front
variable {n : ℕ} {D : Family F (Fin n) (Name p S)} {H : Type}
  {R : Hubs D H} {x : PricedData F} {g : Fin n → Prop}
  {place : End p S → Fin n}
variable {M : ℕ} {d : Mem ℕ}

def preset (x : PricedData F) (M : ℕ) : Packet F :=
  ((x,0,2*M,fun _ => 2*M),0,fun _ _ => 0)

theorem preset_target (x : PricedData F) (M : ℕ) :
    targetPrice (preset x M).1 = 4*(M:ℤ) := by
  change 2*((↑(2*M:ℕ):ℤ)-0) = _
  omega

namespace Physical
variable (a : Physical A e R place g)
include a

theorem gate_head {i : Fin n} (h : g i) : R.hub (R.ofAxis i) = i := by
  rcases R.cover i with u|⟨j,rfl⟩
  · exact u.symm
  rw [a.tip_slot,a.mask] at h
  cases h.1

theorem singles :
    ∃ m : Fin n → Fin n, ∀ i, g i → SingleGate R (R.ofAxis i) (m i) := by
  choose j z using R.exists_tip
  refine ⟨fun i => R.tip (j (R.ofAxis i)),fun i h => ?_⟩
  have b : g (R.hub (R.ofAxis i)) := by rwa [a.gate_head h]
  refine ⟨by rw [a.isolated.onGate _ b]; exact one_ne_zero,a.isolated.silent _ b,?_⟩
  intro k t
  exact congrArg R.tip (a.old_tags (t.trans (z _).symm))

variable [DecidableEq F] [Fintype H]

end Physical
end NR53.Ordinary
