import FastLDMI.Audit.Mass.High
import FastLDMI.Audit.Mass.Checks
import FastLDMI.Audit.Mass.Travel
import FastLDMI.Audit.Mass.Uplift
import FastLDMI.Audit.Mass.Term
import FastLDMI.Audit.Mass.Journal
import FastLDMI.Audit.Mass.Domain

/-! # Numerical increase of every recorded physical command -/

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

variable {B : ℕ} {l₀ : Dual.Limits} (w : Installed p v k)
include w

theorem step (u₀ : Four p v) (a : Command (engine p)) (u : Domain (engine p) (Global.cache p v)
    a.source a.request) (legal : Pieces.Legal l₀ a) (size : History.Small l₀ B) :
    gauge a.result ≤ 2*gauge a.source.raw + (extra p.n B : ℤ) := by
  obtain ⟨x,q,y,c,op⟩ := a
  change gauge y ≤ 2*gauge x.raw + (extra p.n B : ℤ)
  change Domain (engine p) (Global.cache p v) x q at u
  have nn := gauge_nonneg x.raw
  have terms := w.covered.axes
  have pairs : Fintype.card (Fin i) ≤ p.n := w.covered.dim.pairs
  cases u with
  | quiet off =>
    exact paid nn (congrArg mass (History.unchanged ⟨x,q,y,c,op⟩ off)) _ _
  | watch g a h t l f => exact budget nn (watch w g a h t l f op) (top_extra _ _)
  | batch g a h t l s => exact budget nn (batch w g a h t l s op) (top_extra _ _)
  | release g a _ => exact paid nn (u₀.release g a op) _ _
  | maximum g a _ => exact paid nn (u₀.maximum g a op) _ _
  | consume g a _ lo =>
    exact (u₀.consume g a lo op legal size).trans (add_le_add_right (tier_extra pairs _) _)
  | prepare g a _ lo z pos _ =>
    exact (u₀.prepare g a lo z pos op legal size).trans (add_le_add_right (tier_extra pairs _) _)
  | @raise _ _ z _ _ g a _ ask width unit =>
    cases hi : z.high with
    | false => exact budget nn (common_low w g a hi ask width op legal size) (stride_extra terms _)
    | true => exact budget nn (common_high w g a hi ask width unit op) (tick_extra terms _)
  | advance g a _ ask pick width =>
    exact budget nn (forward w g a ask pick width op legal size) (flight_extra terms _)


end
end FastLDMI.Audit.Mass
