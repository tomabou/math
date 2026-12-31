import Rank2.Assembly.Polylog

/-! Combining the rank-only and the recovery time budgets. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Assembly
open Matrix Run Pencil Compress

variable {K L : Type} [Field K] [Field L] {n p m d w v i j k b h C G : ℕ}
    {a : Data n p m K} {B : Basic m K} {s : Support m} {g : Gauge K}
open Extension Code
variable {w' D c : ℕ} {full : Bool} {δ ε : ℝ}

def exponent (full : Bool) (δ : ℝ) := (if full then 7/2 else 599/200) + δ

theorem width_one (m : ℕ) : (1:ℝ) ≤ width m :=
  by exact_mod_cast (show 1 ≤ width m by unfold width; omega)

theorem width_sq {s : ℝ} (hs : 2 ≤ s) (m : ℕ) :
    (width m:ℝ)^2 ≤ (width m:ℝ)^s := by
  simpa using Real.rpow_le_rpow_of_exponent_le (width_one m) hs

theorem first_budget (m w v : ℕ) : firstW m w v ≤ 800*width m^2+w+v := by
  unfold firstW formatW scoreW side matCost width
  ring_nf
  omega

theorem trial_budget (m w v : ℕ) : trialW m w v ≤ 800*width m^2+w+v := by
  unfold trialW scoreW side matCost width
  ring_nf
  omega

theorem base_budget {s e : ℝ} {A V : ℝ} (he : 2 ≤ e) (hs : e ≤ s)
    (hw : (w:ℝ) ≤ A*(width m:ℝ)^s) (hv : (v:ℝ) ≤ V*(width m:ℝ)^e) (hV : 0 ≤ V) :
    ((800*width m^2+w+v : ℕ):ℝ) ≤ (800+A+V)*(width m:ℝ)^s := by
  have ht := hv.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (width_one m) hs) hV)
  push_cast
  linarith [width_sq (he.trans hs) m]

def answerC (A T V : ℝ) := (800+A+V)+(800+T+V)

theorem answer_budget {A T V : ℝ} (hδ : 0 < δ) (hA : 0 < A) (hT : 0 < T) (hV : 0 < V)
    (hw : (w:ℝ) ≤ A*(width m:ℝ)^(599/200+δ))
    (hw' : (w':ℝ) ≤ T*(width m:ℝ)^(5/2+δ))
    (hv : (v:ℝ) ≤ V*(width m:ℝ)^(9/4+δ)) (full : Bool) :
    (answerW full m w w' v:ℝ) ≤ answerC A T V*(width m:ℝ)^(exponent full δ) := by
  have h₁ := (Nat.cast_le (α := ℝ) |>.mpr (first_budget m w v)).trans
    (base_budget (by linarith) (by linarith) hw hv hV.le)
  have h₂ := (Nat.cast_le (α := ℝ) |>.mpr (trial_budget m w' v)).trans
    (base_budget (by linarith) (by linarith) hw' hv hV.le)
  cases full
  · simp only [answerW,todo,Bool.false_eq_true,↓reduceIte,List.length_nil,zero_mul,add_zero,
      exponent,answerC]
    exact h₁.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · simp only [answerW,todo,↓reduceIte,List.length_finRange,exponent,Nat.cast_add,Nat.cast_mul,
      answerC]
    rw [add_mul]
    refine add_le_add ?_ ?_
    · exact h₁.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (width_one m) (by linarith)) (by positivity))
    · have hm : (m:ℝ) ≤ width m := by exact_mod_cast (show m ≤ width m by unfold width; omega)
      refine (mul_le_mul hm h₂ (by positivity) (by positivity)).trans_eq ?_
      rw [show (7/2:ℝ)+δ = 1+(5/2+δ) by ring,Real.rpow_add (by linarith [width_one m]) 1 _,
        Real.rpow_one]
      ring

def unitC (D c : ℕ) (L A T V : ℝ) :=
  (160+20*(c:ℝ))*L + ((18*(D:ℝ)+6)*L)*answerC A T V

theorem unit_budget {A T V L : ℝ} (hδ : 0 < δ) (hA : 0 < A) (hT : 0 < T) (hV : 0 < V)
    (hL : 0 < L) (hl : (logarithm (capacity c m):ℝ)^3 ≤ L*(width m:ℝ)^δ)
    (hw : (w:ℝ) ≤ A*(width m:ℝ)^(599/200+δ))
    (hw' : (w':ℝ) ≤ T*(width m:ℝ)^(5/2+δ))
    (hv : (v:ℝ) ≤ V*(width m:ℝ)^(9/4+δ)) (full : Bool) (D : ℕ) :
    (unitW full D (capacity c m) m w w' v:ℝ) ≤
      unitC D c L A T V*(width m:ℝ)^(exponent full (δ+δ)) := by
  have hh := answer_budget hδ hA hT hV hw hw' hv full
  have ho := (Nat.cast_le (α := ℝ) |>.mpr (overhead_width c m))
  have hf := (Nat.cast_le (α := ℝ) |>.mpr (factor_width D (capacity c m)))
  push_cast at ho hf
  have he : 2 ≤ exponent full δ := by unfold exponent; split <;> linarith
  have h₁ := ho.trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (width_sq he m) (by positivity)) hl (by positivity) (by positivity))
  have h₂ := hf.trans (mul_le_mul_of_nonneg_left hl (by positivity))
  rw [unitW,Nat.cast_add,Nat.cast_mul,unitC,add_mul,
    show exponent full (δ+δ) = exponent full δ + δ by simp only [exponent,add_assoc],
    Real.rpow_add (by linarith [width_one m])]
  refine add_le_add (h₁.trans_eq (by ring)) ?_
  exact (mul_le_mul h₂ hh (by positivity) (by positivity)).trans_eq (by ring)

end Rank2.Assembly

