import FastLDMI.Audit.Mass.Step
import FastLDMI.Audit.Mass.Transmit
import FastLDMI.Audit.Mass.Expansion

/-! # A physical page of the outer scaling driver -/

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

variable {B r d : ℕ}

def quantity (j : Page p) := (commands j.log).length

theorem page_run (w : Installed p v k) (u₀ : Four p v) (a : Stamped v j) (u : History.Small j.limits B) :
    value (cells j.last.raw) + drift j + extra p.n B ≤
      8 ^ quantity j * (value (cells j.start.raw) + extra p.n B) := by
  refine travel_log (q:=cells) j.path.replay ?_
  intro c h
  have z := step w u₀ c (a c h) (Pieces.page w.covered j c h) u
  apply Int.ofNat_le.mp
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,value_eq,value_eq]
  exact z

theorem extent (w : Installed p v k) (u₀ : Four p v) (s : p.n ≤ d)
    (a : Stamped v j) (u : Admitted W r j) :
    debt (root j.last) + drift j + feeCap p.n W + 1 ≤
      8^quantity j * perDigit d * (r + feeCap p.n W + 1) := by
  let R := r + feeCap p.n W + 1
  have f : feeCap p.n W + 1 ≤ R := by unfold R;omega
  obtain ⟨s₀,s₁⟩ := History.collapse s f
  have b := estimate (u.estimate R (by unfold R;omega)) s₀ s₁ f
  have h := page_run w u₀ a b
  have t := (value_small u.mount).trans (Nat.mul_le_mul_right _ (w.covered.axes.trans s))
  have z := one_page_bound h (page_initial s t)
  have b₀ := debtor j.last (domain (cells j.last.raw))
  exact (Nat.add_le_add_right
    (Nat.add_le_add_right (Nat.add_le_add_right b₀ _) _) _).trans z


end
end FastLDMI.Audit.Mass
