import FastLDMI.Rebuild.Kernel
import FastLDMI.TimeSplit.PanelCost

/-!
# Bordered lines under a common principal pivot

A right-hand side f becomes f − B f_R, where B is the principal
pivot and f_R is zero off the pivot. All right-hand sides therefore
transform in a single rectangular product.
-/

namespace FastLDMI.Odd
open Matrix Finset LDMI Polar MM MM.Schur
open scoped Matrix
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {A B : Matrix V V K} {R J : Finset V} {z w f t : V → K} {a b c : K}

def keep (R : Finset V) (f : V → K) := swapOn R 0 f
def drop (R : Finset V) (z : V → K) := swapOn R z 0

def rhs (B : Matrix V V K) (R : Finset V) (f : V → K) :=
  f - B *ᵥ keep R f

def recover (B : Matrix V V K) (R : Finset V) (f w : V → K) (a : K) :=
  swapOn R w (B *ᵥ (w - a • keep R f))

omit [Fintype V] in
theorem drop_scale (R : Finset V) (c : K) (z : V → K) :
    drop R (c • z) = c • drop R z := by
  ext i
  by_cases h : i ∈ R <;> simp [drop,swapOn,h]

theorem dot_swap (R : Finset V) (w y f : V → K) :
    f ⬝ᵥ swapOn R w y = (drop R f) ⬝ᵥ w + keep R f ⬝ᵥ y := by
  rw [dotProduct,dotProduct,dotProduct,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases h : i ∈ R <;> simp [drop,keep,swapOn,h]

theorem recover_dot (alt : Alt B) (f : V → K) (w : V → K) (a : K)
    (s : Supp (J \ R) w) : f ⬝ᵥ recover B R f w a = rhs B R f ⬝ᵥ w := by
  have e : drop R f ⬝ᵥ w = f ⬝ᵥ w := by
    apply sum_congr rfl
    intro i _
    by_cases h : i ∈ R
    · rw [s i (by simp [h]),mul_zero,mul_zero]
    · simp [drop,swapOn,h]
  rw [recover,dot_swap,e,mulVec_sub,mulVec_smul,dotProduct_sub,dotProduct_smul,
    Star.alternating alt,smul_zero,sub_zero,Star.alternate alt,rhs,sub_dotProduct,
    dotProduct_comm w,sub_eq_add_neg]

theorem drop_recover (B : Matrix V V K) (f w : V → K) (a : K)
    (s : Supp (J \ R) w) : drop R (recover B R f w a) = w := by
  ext i
  by_cases h : i ∈ R
  · rw [s i (by simp [h])]
    simp [drop,swapOn,h]
  · simp [drop,swapOn,h,recover]

theorem recover_zero (B : Matrix V V K) (R : Finset V) (f : V → K) :
    recover B R f 0 0 = 0 := by
  ext i
  simp [recover,swapOn]

theorem recover_input (p : LDMI.Pivot A R B) (sub : R ⊆ J)
    (e : Border A J f z a) : recover B R f (drop R z) a = z := by
  have w : drop R z - a • keep R f = swapOn R z (A *ᵥ z) := by
    ext i
    by_cases h : i ∈ R
    · have q := e.eq i (sub h)
      simp [drop,keep,swapOn,h,eq_neg_of_add_eq_zero_left q]
    · simp [drop,keep,swapOn,h]
  have s : B *ᵥ swapOn R z (A *ᵥ z) = swapOn R (A *ᵥ z) z := p z
  rw [recover,w,s]
  ext i
  by_cases h : i ∈ R <;> simp [swapOn,drop,h]

end
end FastLDMI.Odd
