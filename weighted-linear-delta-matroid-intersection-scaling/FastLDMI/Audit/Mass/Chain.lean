import FastLDMI.Audit.Mass.Extent

/-! # Multiplying the per-digit estimates -/

namespace FastLDMI.Audit.Mass
open LDMI Numeric Numeric.Entry Numeric.Dispatch CallTree Global History
noncomputable section
set_option maxHeartbeats 330000
set_option synthInstance.maxSize 2500
set_option maxRecDepth 3700

variable {K : Type} [Field K] [DecidableEq K] {m i t W : ℕ}
    {p : Global.Bank m i K} {v : Global.Vouchers} {k : Global.Prices}
    {h : 0 < m} {j : Page p} {l : List (Page p)} {A : Dual.Instance i K}
    {a : Scaling.Arg (Dual.Instance i K) i}
    {y old : Dual.Result m i (Global.Slot m i K)}
variable {d r : ℕ}

def queue (l : List (Page p)) := (l.map quantity).sum

theorem total (w : Installed p v k) (u₀ : Four p v) (size : p.n ≤ d)
    (h : FollowsPages W r l) (a : ∀ j ∈ l, Stamped v j) :
    displacement l + 1 ≤ 8^queue l * perDigit d ^ l.length *
      (r + feeCap p.n W + 1) := by
  induction h with
  | nil =>
    simp only [queue,displacement,List.map_nil,List.sum_nil,List.length_nil,
      pow_zero,one_mul]
    omega
  | @step r j l t _ ih =>
    have e := extent w u₀ size (a j (List.mem_cons_self ..)) t
    have q := ih (fun x h => a x (List.mem_cons_of_mem j h))
    let k := 8^queue l * perDigit d ^ l.length
    have kp : 1 ≤ k := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (one_digit d))
    have b := add_moved q kp (le_refl (drift j))
    rw [show debt (root j.last) + feeCap p.n W + 1 + drift j =
      debt (root j.last) + drift j + feeCap p.n W + 1 by omega] at b
    have f := b.trans (Nat.mul_le_mul_left k e)
    have u : queue (j::l) = quantity j + queue l := rfl
    have z : displacement (j::l) = drift j + displacement l := rfl
    rw [u,z,List.length_cons,pow_succ,pow_add]
    calc
      _ = displacement l + 1 + drift j := by omega
      _ ≤ _ := f
      _ = _ := by unfold k; ac_rfl

def maximumRun (d W T : ℕ) :=
  8^T * perDigit d ^ History.count d W * (feeCap d W + 1)

theorem accumulated {T : ℕ} (w : Installed p v k) (u₀ : Four p v) (size : p.n ≤ d)
    (h : History.Checked p W l) (a : ∀ j ∈ l, Stamped v j) (t : queue l ≤ T) :
    displacement l + 1 ≤ maximumRun d W T := by
  have u := total w u₀ size h.history a
  have pos := w.covered.pos
  have c : l.length ≤ History.count d W := by
    have z := Scaling.horizon_small (W:=W) pos
    have r := History.size_mono pos size
    have g := h.length
    unfold History.count
    omega
  rw [Nat.zero_add] at u
  exact u.trans <| Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.pow_le_pow_right (by decide) t) (Nat.pow_le_pow_right (one_digit d) c))
    (Nat.add_le_add_right (History.fee_mono pos size W) _)


end
end FastLDMI.Audit.Mass
