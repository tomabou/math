import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.SimpleRing.Basic
import Mathlib.Tactic.Ring

/-!
# A change of coordinates for random defining equations

The binary test uses a field instruction. It does not need the
characteristic as part of the input. Over every finite field this change
is bijective. Over the rationals every resulting equation is Eisenstein.
-/
noncomputable section
namespace WLMI.Uniform

variable {K L : Type} [Field K] [Field L]

def adjust (x : K) : K := by
  classical
  exact if (2 : K) = 0 then x else 4*x + 2

theorem adjust_map (f : K →+* L) (x : K) : f (adjust x) = adjust (f x) := by
  classical
  have h : (2 : K) = 0 ↔ (2 : L) = 0 := by
    rw [← map_eq_zero_iff f f.injective, map_ofNat]
  simp only [adjust, apply_ite f, h, map_add, map_mul, map_ofNat]

theorem adjust_injective : Function.Injective (adjust (K := K)) := by
  intro x y h
  unfold adjust at h
  split at h
  · exact h
  · next hn =>
    have h4 : (4 : K) ≠ 0 := by
      rw [show (4 : K) = 2*2 by ring]
      exact mul_ne_zero hn hn
    exact mul_left_cancel₀ h4 (add_right_cancel h)

def sealEquiv (p d : ℕ) [Fact p.Prime] : (Fin d → ZMod p) ≃ (Fin d → ZMod p) :=
  Equiv.ofBijective (fun v i => adjust (v i))
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h => funext fun i => adjust_injective (congrFun h i), rfl⟩)

@[simp] theorem sealEquiv_apply {p d : ℕ} [Fact p.Prime] (v : Fin d → ZMod p) (i : Fin d) :
    sealEquiv p d v i = adjust (v i) := rfl

end WLMI.Uniform
