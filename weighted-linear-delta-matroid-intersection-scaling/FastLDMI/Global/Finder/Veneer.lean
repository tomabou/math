import FastLDMI.Global.Finder.Tilt

/-! # The grade-preserving part of the stored rows gives precisely the ordered rays -/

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

def assigned (k : V) (X : Matrix V V K) : Matrix V V K :=
  Matrix.of fun i => if i = k then Star.unitVec K k else eraseHub k (X i)

namespace Prepared
variable (d : Prepared k t q φ A X) (pos : 0 < l)
include d pos

theorem upper (n : j ≠ k) :
    lead (-(grow t k l)) (-(grow q k l)) (supplement k t l φ A) k j = 0 := by
  rw [lead_apply]
  split
  · rename_i v
    simp only [Pi.neg_apply,neg_inj,grow,if_pos rfl,if_neg n,ite_true] at v
    rw [far n,trim,if_neg (by omega),zero_mul,sub_zero]
    by_contra z
    have := d.before.below z
    omega
  rfl

theorem nonhub (n : i ≠ k) (h : j ≠ k) :
    lead (-(grow t k l)) (-(grow q k l)) (supplement k t l φ A) i j = X i j := by
  simp only [lead_apply,Pi.neg_apply,neg_inj,grow,if_neg h,if_neg n,sub_left_inj]
  split
  · rename_i e
    rw [far h]
    have w : trim k t l (A *ᵥ φ) i * A k j = 0 := by
      by_cases z : A k j = 0
      · rw [z,mul_zero]
      have := d.before.below z
      rw [trim,if_neg (by omega),zero_mul]
    rw [w,sub_zero,d.before.at_grade e]
  rename_i w
  exact (by_contra fun z => w (d.before.same (Ne.symm z)))

theorem projected :
    Rows (grow t k l) (grow q k l) (supplement k t l φ A) (assigned k X) := by
  refine ⟨d.order pos,?_⟩
  ext i j
  by_cases b : i = k
  · subst i
    by_cases w : j = k
    · subst j
      rw [lead_eq (by simp [grow,d.pivot]),near,d.unit]
      simp [trim,assigned,Star.delta]
    rw [d.upper pos w]
    simp [assigned,Star.delta,Ne.symm w]
  by_cases g : j = k
  · subst j
    simp only [lead_apply,Pi.neg_apply,neg_inj,grow,if_neg b,if_pos rfl,
      ite_true,assigned,of_apply,eraseHub_at]
    split
    · rename_i w
      exact d.silent (l:=l) b (by rw [d.pivot];omega)
    rfl
  rw [d.nonhub pos b g]
  simp [assigned,b,eraseHub,g]

end Prepared

end Shadow

end
end FastLDMI.Global.Finder
