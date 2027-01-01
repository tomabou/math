module

public import Delta.Confidence

/-! Relation to the bound expressed using the largest absolute weight. -/
@[expose] public section

namespace Delta
open Finset
noncomputable section

variable {E F : Type*} [Fintype E] [Field F]

def Input.maxAbs (I : Input E F) := univ.sup I.rho

theorem Input.size_upper (I : Input E F) :
    I.size ≤ (1+I.maxAbs)*Fintype.card E := by
  have he := sum_le_sum (s := univ) fun i hi => le_sup (f := I.rho) hi
  rw [sum_const,card_univ,smul_eq_mul] at he
  rw [Input.size,add_mul,one_mul,mul_comm I.maxAbs]
  exact Nat.add_le_add_left he _

theorem Input.size_lower (I : Input E F) : Fintype.card E ≤ I.size :=
  Nat.le_add_right _ _

theorem constant_nonneg {C : ℝ} (hc : 0 ≤ C) (ω : ℝ) (k : ℕ) : 0 ≤ constant ω C k := by
  unfold constant
  positivity

theorem bound_max (I : Input E F) (hn : 0 < Fintype.card E) {C : ℝ} (hc : 0 ≤ C)
    (ω : ℝ) (k : ℕ) :
    bound ω C k (Fintype.card E) I.size ≤ constant ω C k *
      (1+(I.maxAbs:ℝ)) * (Fintype.card E:ℝ)^ω * (logs I.size:ℝ)^32 := by
  have hp : (Fintype.card E:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hu : (I.size:ℝ) ≤ (1+(I.maxAbs:ℝ)) * Fintype.card E := by exact_mod_cast I.size_upper
  have hc' := constant_nonneg hc ω k
  rw [bound,ite_eq_right hn.ne']
  calc
    _ ≤ constant ω C k * (Fintype.card E:ℝ)^(ω-1) * ((1+(I.maxAbs:ℝ)) * Fintype.card E)
        * (logs I.size:ℝ)^32 := by gcongr
    _ = _ := by
      have he : (Fintype.card E:ℝ)^(ω-1) * Fintype.card E = (Fintype.card E:ℝ)^ω := by
        rw [← Real.rpow_add_one hp,sub_add_cancel]
      rw [← he]
      ring

theorem bound_nonzero_weight (I : Input E F) (hn : 0 < Fintype.card E) (hw : 1 ≤ I.maxAbs)
    {C : ℝ} (hc : 0 ≤ C) (ω : ℝ) (k : ℕ) :
    bound ω C k (Fintype.card E) I.size ≤ 2*constant ω C k *
      (I.maxAbs:ℝ) * (Fintype.card E:ℝ)^ω * (logs I.size:ℝ)^32 := by
  have hc' := constant_nonneg hc ω k
  have hh : 1 ≤ (I.maxAbs:ℝ) := by exact_mod_cast hw
  refine (bound_max I hn hc ω k).trans ?_
  rw [mul_assoc 2, mul_left_comm 2 (constant ω C k)]
  gcongr
  linarith

end
end Delta
