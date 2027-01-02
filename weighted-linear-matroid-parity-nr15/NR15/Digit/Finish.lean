import NR15.Digit.Scale

/-! Terminal conversion and the paid compression of private pairs. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Digit
open NR53 NR53.Phase
variable {F : Type} [Field F] [DecidableEq F] {σ : ℝ}

abbrev Output (F : Type) := Mem Bool × Mem Bool × NR53.Bundle.Slot F

def sheet (t : Stage F) (v : Output F) : NR53.Bundle F :=
  ((t.x.rows,t.x.pairs,v.2.2.1),v.2.2.2)

def done (t : Stage F) (v : Output F) : Carry F := (v.1,v.2.1,(sheet t v).pack)

def Exact (t : Stage F) (v : Output F) :=
  Sheet t.x.matrix (markedCost t.x.weight (t.x.decode v.2.1)) (t.x.decode v.1)
    (sheet t v).a (sheet t v).d

theorem Exact.done_ok {t : Stage F} {v : Output F} (u : Exact t v) :
    Invariant t.x (done t v) ∧ Recorded t.x (done t v) := by
  have o := (sheet t v).pack_spec (L:=t.x.matrix)
    (w:=markedCost t.x.weight (t.x.decode v.2.1)) (J:=t.x.decode v.1) t.pos u
  exact ⟨o.2.1,o.1,o.2.2.2.1⟩

theorem Exact.prepared {t : Stage F} {v : Output F} (u : Exact t v) :
    (sheet t v).Prepared :=
  ⟨t.pos,t.x.matrix,markedCost t.x.weight (t.x.decode v.2.1),t.x.decode v.1,u⟩

theorem rate_mono {r p d k : ℕ} {τ : ℝ} (hr : 0 < r) (st : σ ≤ τ) (h : d ≤ k) :
    rate σ d r p ≤ rate τ k r p := by
  have a := Real.rpow_le_rpow_of_exponent_le
    (show (1:ℝ) ≤ r by exact_mod_cast hr) st
  have b := pow_le_pow_right₀
    (show (1:ℝ) ≤ logFactor (p+r) by exact_mod_cast logFactor_pos _) h
  unfold rate
  exact mul_le_mul (mul_le_mul_of_nonneg_right a (by positivity)) b
    (by positivity) (by positivity)

theorem packing_rate (y : NR53.Bundle F) {k : ℕ} (t : Stage F)
    (a : y.cap ≤ k*t.x.rows) (b : y.span ≤ k*t.x.pairs) (h : 0 ≤ σ) (d : ℕ) :
    NR53.Bundle.fullRate (σ+1) y ≤ scale σ k 1 * t.bill σ (d+1) := by
  have g : y.m ≤ y.span+y.cap := by unfold NR53.Bundle.cap; omega
  have u : NR53.Bundle.fullRate (σ+1) y ≤ rate σ 1 y.cap y.span := by
    unfold NR53.Bundle.fullRate NR53.Bundle.rate wideTime rate
    rw [add_sub_cancel_right,pow_one]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (logFactor_mono g)) (by positivity)
  exact (u.trans (rate_le _ h a b)).trans (mul_le_mul_of_nonneg_left
    (rate_mono t.pos le_rfl (by omega)) (by positivity))

/-- The uncompressed sheet is returned in its logical size. The two
linear bounds allow constant private storage per row in the intermediate
representation even for an arbitrarily wide input. -/
structure Sheets (F : Type) [Field F] [DecidableEq F] (σ : ℝ) where
  degree : ℕ
  delay : ℕ
  factor : ℕ
  emit : Stage F → Output F
  correct : ∀ t, Exact t (emit t)
  rows : ∀ t, (sheet t (emit t)).cap ≤ factor*t.x.rows
  cols : ∀ t, (sheet t (emit t)).span ≤ factor*t.x.pairs
  paid : Paced F Stage.input emit (fun t => t.bill σ degree) (fun t => t.limit delay)

namespace Sheets
variable (z : Sheets F σ)

theorem paid_done (h : 5/4 < σ) :
    Paced F Stage.input (fun t => done t (z.emit t))
      (fun t => t.bill σ (z.degree+1)) (fun t => t.limit z.delay) := by
  have p : 0 ≤ σ := by linarith
  have s : ProductSpec F (σ+1) (fun n b => b ≤ n) := by
    rw [show σ+1 = 9/4 + (σ-5/4) by ring]
    exact square_product F _ (by linarith)
  have v := NR53.Bundle.paid_pack s (by linarith)
    (x:=fun t => sheet t (z.emit t)) (fun t => (z.correct t).prepared)
  have w := v.grow (U:=fun t => t.bill σ (z.degree+1)) (scale σ z.factor 1)
    (fun t => packing_rate _ t (z.rows t) (z.cols t) p z.degree)
  have a := z.paid.mono (U:=fun t => t.bill σ (z.degree+1))
    (fun t => rate_mono t.pos le_rfl (Nat.le_succ z.degree))
  have u := Paced.input (F:=F) (a:=Stage.input (F:=F))
    (T:=fun t => t.bill σ (z.degree+1)) (Q:=fun t => t.limit z.delay)
  have f := u.fst.fst
  have g := a.snd.snd
  exact a.fst.pair (a.snd.fst.pair
    (((f.fst.pair (f.snd.pair g.fst)).pair g.snd).thenPaid w))

def passes (h : 5/4 < σ) : Passes F σ where
  degree := z.degree + 1
  delay := z.delay
  next := fun t => done t (z.emit t)
  valid := fun t => (z.correct t).done_ok
  cost := z.paid_done h

end Sheets

end NR15.Digit
