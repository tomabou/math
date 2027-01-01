module

public import Delta.Cost
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Real multiplication exponent. The hypothesis is a family of proofs in
the primitive language. Its conclusion is also supplied unconditionally
for ordinary cubic multiplication. -/
@[expose] public section

namespace Delta
noncomputable section

def SquareTime (F : Type*) [Field F] (ω C : ℝ) :=
  ∀ b : ℕ, 0 < b → ∃ z : ℕ, (z:ℝ) ≤ C * (b:ℝ)^ω ∧
    BuildMat raw (Plan.initial (sqInput (F := F) (b := b))) z (fun w => w.1*w.2)

theorem cubic_time (F : Type*) [Field F] : SquareTime F 3 3 := by
  intro b hb
  refine ⟨(2*b+1)*b*b,?_,square_cubic F b b hb le_rfl⟩
  push_cast
  rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  have h : 1 ≤ (b:ℝ) := by exact_mod_cast hb
  calc
    _ ≤ (3*(b:ℝ))*b*b := by gcongr; linarith
    _ = _ := by push_cast; ring

variable {F : Type*} [Field F] {n k L : ℕ} {ω C : ℝ}

def tariff (ω C : ℝ) (n : ℕ) : Rate :=
  ⟨40*n,⌈C*(40*(n:ℝ))^(ω-2)⌉₊+1,Nat.succ_pos _⟩

theorem SquareTime.available (f : SquareTime F ω C) (hw : 2 ≤ ω) (hc : 0 ≤ C) (n : ℕ) :
    Square F (tariff ω C n) := by
  intro b hb hl
  obtain ⟨z,hz,h⟩ := f b hb
  apply h.weaken
  have hp : 0 < (b:ℝ) := by exact_mod_cast hb
  have hle : (b:ℝ) ≤ 40*n := by exact_mod_cast (show b ≤ 40*n from hl)
  have h₀ : C * (b:ℝ)^(ω-2) ≤ ((tariff ω C n).price:ℝ) := by
    refine le_trans (b := C*(40*(n:ℝ))^(ω-2)) (by gcongr) ?_
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_mul,Nat.cast_mul]
  refine hz.trans ?_
  calc
    _ = C*(b:ℝ)^(ω-2)*b*b := by
      conv_lhs => rw [show ω = ω-2+2 by ring, Real.rpow_add hp, Real.rpow_two]
      ring
    _ ≤ _ := by gcongr

theorem price_bound (hw : 2 ≤ ω) (hc : 0 ≤ C) (hn : 0 < n) :
    ((tariff ω C n).price:ℝ) ≤ (C*40^(ω-2)+2)*(n:ℝ)^(ω-2) := by
  have hh : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp := Real.one_le_rpow hh (sub_nonneg.mpr hw)
  have e := Nat.ceil_lt_add_one (show 0 ≤ C * (40*(n:ℝ))^(ω-2) from
    mul_nonneg hc (Real.rpow_nonneg (by positivity) _))
  simp only [tariff,Nat.cast_add,Nat.cast_one]
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 40) (Nat.cast_nonneg _)] at e
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 40) (Nat.cast_nonneg _)]
  linarith

def constant (ω C : ℝ) (k : ℕ) : ℝ := 1200000000000000 * (k:ℝ) * (C*40^(ω-2)+2)

def bound (ω C : ℝ) (k n L : ℕ) : ℝ :=
  if n = 0 then 1 else constant ω C k * (n:ℝ)^(ω-1) * (L:ℝ) * (logs L:ℝ)^32

theorem cost_bound (hw : 2 ≤ ω) (hc : 0 ≤ C) (hn : 0 < n) (hl : n ≤ L) (hk : 0 < k) :
    (charge (tariff ω C n) (width n) (k*width n) n L : ℝ) ≤ bound ω C k n L := by
  rw [bound,ite_eq_right hn.ne']
  have hz := charge_bound (tariff ω C n) hn hl hk
  have h := (Nat.cast_le (α := ℝ)).mpr hz
  push_cast at h
  have hp : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  refine h.trans ?_
  calc
    _ ≤ 1200000000000000 * (k:ℝ) * ((C*40^(ω-2)+2)*(n:ℝ)^(ω-2))*n*L*(logs L:ℝ)^32 := by
        gcongr
        exact price_bound hw hc hn
    _ = _ := by
      rw [constant,show ω-1 = ω-2+1 by ring, Real.rpow_add_one hp]
      ring

end
end Delta
