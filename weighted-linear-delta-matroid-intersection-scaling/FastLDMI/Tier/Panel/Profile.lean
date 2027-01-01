import FastLDMI.Tier.Service.Rate
import FastLDMI.Envelope.Profile

/-! # Growth of the common solver tariff -/

namespace FastLDMI.Tier.Panel
open Service Envelope Scaling

noncomputable section

def multiplier (B C ε : ℝ) := (2000001:ℝ)*(2+(Service.base B C ε + 1))*(1+3)^2

theorem profile {B C ε : ℝ} (b : 0 ≤ B) (c : 0 ≤ C) (e : 0 ≤ ε) {N : ℕ} (h : 0 < N) :
    Profile (rate B C ε N) N 2 (multiplier B C ε) ε := by
  have z : 0 ≤ Service.base B C ε := by unfold Service.base MM.Schur.factor; positivity
  have f := (Profile.fixed 1 N).plus (Profile.ceil h z e) h
  have t := ((Profile.bit N).plus (Profile.fixed 2 N) h).power 2
  have p := ((Profile.fixed 2000000 N).times f h).times t h
  norm_num [multiplier,rate,TimeSplit.factor,max_eq_right e] at p ⊢
  exact p

end
end FastLDMI.Tier.Panel
