import NR15.Flag.RatesEnvelope
import NR15.Flag.RailArrival
import NR53.Charge
set_option autoImplicit false
noncomputable section
namespace NR15.Root.Solo.Relaunch
open NR53 NR15.Flag NR15.Flag.StaticCost
open NR53.Repair.Actual.Middle.Veil.Pinnacle.Express.Ledger (gain gain_lower)
variable {N H M R B k : ℕ} {δ : ℝ}


theorem consent_cap (dt : 0 < δ) :
    Consent.charge δ H N R ≤ StaticCost.cap δ N H R 0 0 := by
  have g : ((4*(H*H):ℕ):ℝ)^δ ≤ gain δ H := by
    rw [show 4*(H*H) = 2*H*(2*H) by ring]
    exact gain_lower dt _ (by omega)
  have q : (logFactor (90*N):ℝ) ≤ 4*((logFactor (36*N):ℝ)+1) := by
    have u := logFactor_scale (show 90*N ≤ 3*(36*N) by omega)
    exact_mod_cast (show logFactor (90*N) ≤ 4*(logFactor (36*N)+1) by omega)
  unfold Consent.charge
  push_cast
  apply le_trans (b:=gain δ H * (60000 * ((H:ℝ)*H) * N * R * (4*((logFactor (36*N):ℝ)+1))^3))
  · have gp : 0 ≤ gain δ H := by unfold gain; positivity
    gcongr
    simpa using g
  unfold StaticCost.cap
  push_cast
  rw [show gain δ H * (60000 * ((H:ℝ)*H) * N * R * (4*((logFactor (36*N):ℝ)+1))^3) =
      3840000 * ((logFactor (36*N):ℝ)+1)^3 * (6*(H:ℝ)+1)^(2*δ) * ((N:ℝ)*H*H*R) by
        unfold gain;ring]
  gcongr <;> norm_num

theorem rail_ticket (s : StaticCost.Shape N H R) (dt : 0 < δ) :
    Rail.total δ N H R ≤ envelope δ N H (R+R) B k := by
  have u := s.envelope_rail (B:=B) (k:=k) dt
  have v := (consent_cap (N:=N) (R:=R) dt).trans (s.envelope_base (B:=B) (k:=0) dt)
  have w := add_le_add u v
  unfold Rail.total
  apply w.trans
  rw [StaticCost.factor, StaticCost.factor, StaticCost.factor]
  push_cast
  exact le_of_eq (by ring)

end NR15.Root.Solo.Relaunch

