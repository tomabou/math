import FastLDMI.Global.Finder.Fibre

/-! # All higher-price errors are absorbed strictly below the new grades -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Finder
open Polar Bundle Arms Arbor
noncomputable section

namespace Shadow
open Heavy
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {k h p i j : V} {s : Slots V} {B : Matrix V V K} {f : V → K}
    {q r : V → ℤ} {l : ℤ} {n b γ L : ℕ} {v : Axis V}
    {E X A D T : Matrix V V K} {φ η : V → K} {t : V → ℤ}
    {u : Record V K} {m : Heavy.Machine V K}

structure Prepared (k : V) (t q : V → ℤ) (φ : V → K) (A X : Matrix V V K) : Prop where
  before : Rows t q A X
  base : Ready q k φ
  pivot : t k = q k
  test : X *ᵥ exactRow q k φ = Star.unitVec K k

namespace Prepared
variable (d : Prepared k t q φ A X)
include d

theorem unit : (A *ᵥ φ) k = 1 := by
  change A k ⬝ᵥ φ = _
  rw [d.before.read_at d.base d.pivot]
  exact (congrFun d.test k).trans (by simp [Star.delta])

theorem silent (n : i ≠ k) (p : t i ≤ t k + 2*l) : supplement k t l φ A i k = 0 := by
  rw [near,d.unit,mul_one,trim]
  by_cases g : t k < t i
  · rw [if_pos ⟨g,p⟩,sub_self]
  rw [if_neg (fun w => g w.1),sub_zero]
  by_contra h
  have a := d.before.dot d.base.downward h
  have e := le_antisymm ((not_lt.mp g).trans_eq d.pivot) a
  exact h ((d.before.read_at d.base e).trans
    ((congrFun d.test i).trans (by simp [Star.delta,Ne.symm n])))

theorem lower (w : supplement k t l φ A i j ≠ 0) (n : j ≠ k) :
    q j ≤ t i := by
  rw [far n] at w
  by_cases g : A i j = 0
  · rw [g,zero_sub] at w
    have p := ne_of_apply_ne Neg.neg (w.trans_eq (neg_zero (G:=K)).symm)
    have y := d.before.below (right_ne_zero_of_mul p)
    have z := left_ne_zero_of_mul p
    unfold trim at z
    split at z
    · rename_i t; exact y.trans t.1.le
    contradiction
  exact d.before.below g

theorem order (p : 0 < l) :
    Respects (-(grow t k l)) (-(grow q k l)) (supplement k t l φ A) := by
  intro i j w
  simp only [Pi.neg_apply,neg_le_neg_iff,grow]
  by_cases g : j = k
  · subst j
    rw [if_pos rfl]
    split
    · subst i; rw [d.pivot]
    rename_i n
    have m : ¬ t i ≤ t k + 2*l := fun v => w (d.silent n v)
    rw [d.pivot] at m
    omega
  rw [if_neg g]
  have q := d.lower w g
  split <;> omega

end Prepared

end Shadow

end
end FastLDMI.Global.Finder
