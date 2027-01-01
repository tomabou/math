import FastLDMI.Audit.Mass.Moves
import FastLDMI.Audit.Mass.Prices
import FastLDMI.Audit.MassHigh.Signature
import FastLDMI.Global.Join.Unit
import FastLDMI.Window.Convoy.Program

/-! # Postconditions required of the installed concrete callbacks -/

namespace FastLDMI.Audit.Mass
open Global Gliding Distance Numeric Numeric.Dispatch
noncomputable section

set_option maxHeartbeats 240000
set_option synthInstance.maxSize 2700
set_option maxRecDepth 3700

structure Installed {t m : ℕ} {I K : Type} [Field K] [DecidableEq K] [Fintype I]
    [DecidableEq I] (p : Global.Machine t m I K) (v : Vouchers) (k : Global.Prices) : Prop where
  covered : Global.Covered p v k
  high : High p.high (Fin m) p.data p.n v.cap
  moves : Moves p.motion p.data (List.finRange m) p.n
  prices : ∀ (B : HeapTree t m) (Z : SiteGrid (Fin t) I (Fin m)), Mass.Prices p.cfg p.pricer v.exchange p.n p.base
    (Gliding.Numeral.site (twice B) Z)

def Physical : Prop :=
  ∀ {ε : ℝ} (a : Global.Arithmetic ε) {K : Type} [Field K] [DecidableEq K]
    {m i N u D : ℕ} {data : Global.Label m i} (h : Global.Geometry m i N u data)
    {e : Equipment m i K} {f : ScaleFees} {k : Global.Prices},
    e.lower = Gliding.Convoy.program a.kernels K m i N u data h →
    e.unit = Global.unitMotion a.kernels h →
    High e.upper (Fin m) data N (largeLimit N) →
    Global.Covered (a.driver h D e) (a.vouchers f N data.M) k →
    Mass.Installed (a.driver h D e) (a.vouchers f N data.M) k


end
end FastLDMI.Audit.Mass
