import NR15.Tier.PrimeFinish
import NR15.Flag.Station
/-! A single paid look at the final bare state reconstructs the full
numerical surface and returns the depth bound required for packing. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Digit.Close
open NR53 NR53.Phase NR53.Branched NR53.Phys NR53.Phys.Bands NR53.Front
open NR15.Tier.Study Finset NR53.Substitute.Pool
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {t : Stage F} {x : Digit.Frame F}
  {σ : ℝ} {k d : ℕ}

open NR15.Flag
variable {δ : ℝ} {X : Stage F → Digit.Frame F}

namespace Ending
variable (u : Ending t x)
include u

theorem stay : Renew.Allowed t x x.1.1 := .stay u.stored u.prepared u.sums

theorem reset_ok : Ending t (reset t x) :=
  ⟨u.stay.stored,u.prepared,Renew.fresh_sums (m:=Chart.renew (pageAt t x) x.2.2),u.empty⟩

theorem pristine : Renew.Fresh (reset t x) (span t) :=
  u.stay.pristine (m:=Chart.renew (pageAt t x) x.2.2) le_rfl

theorem small : Renew.Small (reset t x) (span t) :=
  u.pristine.light (sup t).2.2.1 (u.reset_ok.full.reader_ready u.reset_ok.sums)

theorem restart_rate (w : Renew.Small x (volume t)) (y : 0 < δ)
    (e : σ = 3/2+δ) (m : 2 ≤ k) :
    Renew.time δ t x ≤ ↑(Tier.Study.factor σ)*t.bill σ k := by
  have b := radius_bound t
  have z : 0 < radius t := Nat.succ_pos _
  have h := u.stay.rate b.1 b.2.2 w (Nat.le_mul_of_pos_right _ z) y
  have r := scaled_bill (radius t) (span t) δ z
  rw [← e] at r
  have v := high_bound t
  have q := Digit.rate_le 2 (show 0 ≤ σ by linarith) v.2.1 v.2.2
  rw [Tier.Study.factor,Nat.cast_mul,Nat.cast_ofNat,mul_assoc]
  exact (h.trans r).trans (mul_le_mul_of_nonneg_left
    (q.trans (mul_le_mul_of_nonneg_left (Digit.rate_mono t.pos le_rfl m) (by positivity))) (by positivity))

end Ending

theorem reset_paid (y : 0 < δ) (u : ∀ t, Ending t (X t)) :
    Paced F (fun t => t.record (X t)) (fun t => panel (reset t (X t)))
      (fun t => Renew.time δ t (X t)) (fun t => Renew.lag (X t)) := by
  have p := (Renew.paid_turn (T:=id) (X:=X) (U:=fun t => (X t).1.1) y
    (fun t => (u t).stay)).fst
  have q := (Renew.paid_full (T:=id) (X:=X) (U:=fun t => (X t).1.1) y
    (fun t => (u t).stay)).fst
  have b := Paced.input (F:=F) (a:=fun t => t.record (X t))
    (T:=fun t => Renew.time δ t (X t)) (Q:=fun t => Renew.lag (X t))
  exact (b.pair b.snd.fst.fst).seq (((p.fst.fst.pair (p.fst.snd.fst.pair q))).pair p.snd)

theorem reset_billed (s : 3/2 < σ) (m : 2 ≤ k) (l : 1 ≤ d)
    (u : ∀ t, Ending t (X t)) (w : ∀ t, Renew.Small (X t) (volume t)) :
    Paced F (fun t => t.record (X t)) (fun t => panel (reset t (X t)))
      (fun t => t.bill σ k) (fun t => t.limit d) := by
  have y : 0 < σ - 3/2 := by linarith
  apply higher_reserve ((reset_paid y u).grow (Tier.Study.factor σ)
    (fun t => (u t).restart_rate (w t) y (by ring) m)) 72001
  intro t
  have b := radius_bound t
  exact ((u t).stay.lag_le b.1 b.2.2).trans (scaled_lag _ l)

end NR15.Digit.Close
