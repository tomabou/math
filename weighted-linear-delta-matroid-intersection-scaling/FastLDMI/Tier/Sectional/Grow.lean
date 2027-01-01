import FastLDMI.Tier.Sectional.Score

/-! # Price changes through one positive-length branch -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Sectional
open Polar Bundle Arbor
noncomputable section
variable {I J L K : Type} [DecidableEq I] [DecidableEq J] [DecidableEq L] [Field K]
  {C P : I → Prop} {D : J → Prop} {E : L → Prop}
  {A : Matrix I J K} {B : Matrix J L K} {X Y : Matrix I I K}
  {i j : I}

variable [Fintype I] {F G : Polar.Change I K} {R : Rep I K}
  {U W : Finset I} {x : H I → K}

variable {q r : I → ℤ} {D E : Finset I} {l : ℤ}

def raised (C : I → Prop) (h : I) (l : ℤ) (q : I → ℤ) :=
  extend C (grow q h l) q

def tax (C : I → Prop) (h : I) (l : ℤ) (q : I → ℤ) :=
  (∑ i, q i) - ∑ i, raised C h l q i

omit [Fintype I] in
theorem grow_value (q : I → ℤ) (h : I) (l : ℤ) (D : Finset I) :
    cost (grow q h l) D =
      cost q D + (if h ∈ D then 2*l else 0) - (D.card : ℤ)*l := by
  have w : grow q h l = fun i => q i + (if i = h then 2*l else 0) - l := by
    ext i
    rw [grow]
    split_ifs <;> omega
  rw [w]
  unfold cost
  rw [sum_sub_distrib,sum_add_distrib,sum_ite_eq',sum_const]
  simp [nsmul_eq_mul]

omit [Fintype I] in
theorem grow_le (q : I → ℤ) (h : I) (u : 0 ≤ l) (e : D.card % 2 = 0) :
    cost (grow q h l) D ≤ cost q D := by
  rw [grow_value]
  by_cases d : h ∈ D
  · rw [if_pos d]
    have p := Finset.card_pos.mpr ⟨h,d⟩
    have a : (2:ℤ) ≤ D.card := by omega
    nlinarith
  rw [if_neg d]
  have : 0 ≤ (D.card:ℤ)*l := by positivity
  omega

theorem rise_le (C : I → Prop) (q : I → ℤ) (h : I) (u : 0 ≤ l)
    (e : (within C D).card % 2 = 0) :
    score (raised C h l q) D ≤ score q D + tax C h l q := by
  have b := grow_le q h u e
  rw [score_eq,score_eq,tax,raised,extend_cost]
  omega

theorem rise_exact (C : I → Prop) (q : I → ℤ) (h : I) (l : ℤ)
    (e : score (raised C h l q) D = score q D + tax C h l q) :
    cost (grow q h l) (within C D) = cost q (within C D) := by
  rw [score_eq,score_eq,tax,raised,extend_cost] at e
  omega

omit [Fintype I] in
theorem raised_eq (C : I → Prop) (h : I) (q : I → ℤ) (l : ℤ) :
    raised C h l q = (fun i => q i) + raised C h l (0:I → ℤ) := by
  classical
  ext i
  simp only [raised,extend,grow,Pi.add_apply,Pi.zero_apply]
  split_ifs <;> omega

theorem tax_eq (C : I → Prop) (h h' : I) (q r : I → ℤ) (l : ℤ)
    (z : C h) (g : C h') : tax C h l q = tax C h' l r := by
  have w (h : I) (q : I → ℤ) (a : C h) : tax C h l q =
      -(2*l - ((within C univ).card : ℤ)*l) := by
    change cost q univ - cost (extend C (grow q h l) q) univ = _
    rw [extend_cost,grow_value,if_pos ((mem_within ..).mpr ⟨mem_univ _,a⟩)]
    omega
  rw [w _ _ z,w _ _ g]

end
end FastLDMI.Tier.Sectional
