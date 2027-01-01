import FastLDMI.Global.Finder.Pure

/-! # Removing the physical hub contribution on its active price interval -/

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

def trim (k : V) (t : V → ℤ) (l : ℤ) (y : V → K) (i : V) :=
  if t k < t i ∧ t i ≤ t k+2*l then y i else 0

def shave (k : V) (η : V → K) (A : Matrix V V K) :=
  Matrix.of fun i => A i - η i • A k

omit [Fintype V] [DecidableEq V] in
theorem shave_apply (k : V) (η : V → K) (A : Matrix V V K) (i j : V) :
    shave k η A i j = A i j - η i * A k j := rfl

theorem shave_right (k : V) (η : V → K) (A E : Matrix V V K) :
    shave k η A * E = shave k η (A*E) := by
  ext i j
  rw [mul_apply,shave_apply,mul_apply,mul_apply,Finset.mul_sum,← Finset.sum_sub_distrib]
  exact sum_congr rfl fun l _ => by rw [shave_apply];ring

theorem shave_vec (k : V) (η : V → K) (A : Matrix V V K) (x : V → K) (i : V) :
    (shave k η A *ᵥ x) i = (A *ᵥ x) i - η i * (A *ᵥ x) k := by
  change (A i - η i • A k) ⬝ᵥ x = _
  rw [sub_dotProduct,smul_dotProduct]
  rfl

def supplement (k : V) (t : V → ℤ) (l : ℤ) (φ : V → K) (A : Matrix V V K) :=
  shave k (trim k t l (A *ᵥ φ)) A * (fan k φ)ᵀ

theorem far (n : j ≠ k) :
    supplement k t l φ A i j = A i j - trim k t l (A *ᵥ φ) i * A k j := by
  have w : (fan k φ)ᵀ.col j = (1 : Matrix V V K).col j := by
    change fan k φ j = _
    rw [fan,updateRow_ne n]
    ext; simp [Matrix.one_apply,eq_comm]
  rw [supplement,mul_apply]
  simp_rw [show ∀ i, (fan k φ)ᵀ i j = (1 : Matrix V V K) i j from fun i => congrFun w i]
  rw [← mul_apply,mul_one,shave_apply]

theorem near :
    supplement k t l φ A i k = (A *ᵥ φ) i - trim k t l (A *ᵥ φ) i * (A *ᵥ φ) k := by
  rw [supplement,mul_apply,← shave_vec]
  have w : ∀ j, (fan k φ)ᵀ j k = φ j := fun j => congrFun (updateRow_self ..) j
  simp_rw [w]
  rfl

end Shadow

end
end FastLDMI.Global.Finder
