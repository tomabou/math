import NR15.Flag.RatesEnvelope
import NR15.Root.MdFileDues
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.StaticCost
open NR53 NR53.Repair.Actual.Middle.Veil
open Pinnacle.Express
open Pinnacle.Express.Ledger (L gain rich rich2 logarithm gain_one gain_lower)
open NR15 NR15.Root
variable {δ : ℝ} {n d p N H M a b t T k Q : ℕ}


variable {B K J R U steps : ℕ}

open NR53.Wedge.Spin.Deferred.Ledger.Pack

theorem tall_log :
    (logFactor (128*N):ℝ) ≤ 5*L N := by
  have v : logFactor (128*N) ≤ 5*logFactor (36*N) := by
    simpa only [show 4+1=5 by decide] using
      (logFactor_scale (n:=36*N) (k:=4) (m:=128*N) (by omega))
  exact le_trans (show (logFactor (128*N):ℝ) ≤ 5*(logFactor (36*N):ℝ) by exact_mod_cast v)
    (by unfold L; linarith)

namespace Shape
variable (s : Shape N H M)
include s

theorem archive_small (dt : 0 < δ) (small : 2*(M*M) ≤ H) :
    Rank.archivePrice δ N H M * (logFactor (128*N):ℝ) ≤ cap δ N H M 0 0 := by
  have u : 8192*((H:ℝ)*H)+1 ≤ 8193*(H:ℝ)^2 := by linarith [s.plan.height2]
  have w : 128*(N:ℝ)+1 ≤ 129*(N:ℝ) := by linarith [s.plan.N_one]
  have j : 0 ≤ L N := by unfold L; positivity
  have a : 0 ≤ Ledger.core N H 1 0 0 0 0 := by unfold Ledger.core Ledger.size L; positivity
  apply allot (C:=30000000) _ (by norm_num)
  rw [Rank.archivePrice,ite_eq_left small,add_zero,area]
  push_cast
  calc
    _ ≤ 8193*(H:ℝ)^2*(129*(N:ℝ))*(5*L N)*(5*L N) := by
      have y := tall_log (N:=N)
      gcongr
    _ = 26422425 * Ledger.core N H 1 0 0 0 0 := by
      unfold Ledger.core Ledger.size
      push_cast
      ring
    _ ≤ 30000000 * _ := mul_le_mul_of_nonneg_right (by norm_num) a
    _ ≤ _ := mul_le_mul_of_nonneg_left (s.covered dt) (by norm_num)

theorem envelope_archive (dt : 0 < δ) (small : 2*(M*M) ≤ H) :
    Rank.archivePrice δ N H M * (logFactor (128*N):ℝ) ≤ envelope δ N H M B k :=
  (s.archive_small dt small).trans (s.envelope_base dt)

theorem envelope_archive₀ (dt : 0 < δ) (small : 2*(M*M) ≤ H) :
    Rank.archivePrice δ N H M ≤ envelope δ N H M B k :=
  (le_mul_of_one_le_right
    (zero_le_one.trans (show (1:ℝ) ≤ Rank.archivePrice δ N H M by
      rw [Rank.archivePrice,ite_eq_left small,add_zero]
      exact one_le_mul_of_one_le_of_one_le (area_budget _ _) (by exact_mod_cast logFactor_pos _)))
    (show (1:ℝ) ≤ logFactor (128*N) by exact_mod_cast logFactor_pos _)).trans
      (s.envelope_archive dt small)

theorem envelope_ledger (dt : 0 < δ) (w : n ≤ N) (j : steps ≤ 10*(H*H)) :
    NR53.Wedge.Spin.Deferred.Ledger.allowance n steps ≤ envelope δ N H M B k := by
  have q : (n:ℝ) ≤ N := by exact_mod_cast w
  have r : (steps:ℝ) ≤ 10*((H:ℝ)*H) := by exact_mod_cast j
  have a : 2*(n:ℝ)+1 ≤ 3*(N:ℝ) := by linarith [s.plan.N_one]
  have c : 2*(steps:ℝ)+1 ≤ 21*(H:ℝ)^2 := by linarith [s.plan.height2]
  refine le_trans ?_ (s.envelope_base dt)
  apply allot (C:=63) _ (by norm_num)
  unfold NR53.Wedge.Spin.Deferred.Ledger.allowance
  calc
    _ ≤ 3*(N:ℝ)*(21*(H:ℝ)^2) := by gcongr
    _ = 63*((N:ℝ)*H^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (s.base.trans (expand dt)) (by norm_num)

theorem envelope_migrate (dt : 0 < δ) :
    Macro.Migrate.cost N H ≤ envelope δ N H M B k :=
  (s.bounds dt).migrate.trans (s.envelope_base dt)

theorem envelope_tally (dt : 0 < δ) :
    Slice.tally δ N H (2*H*M) ≤ envelope δ N H M B k :=
  (s.bounds dt).tally.trans (s.envelope_base dt)

theorem envelope_tilt (dt : 0 < δ) :
    Tilt.allowance δ N H M ≤ envelope δ N H M B k :=
  (allot (s.extra dt) (by norm_num)).trans (s.envelope_base dt)

theorem envelope_thin (dt : 0 < δ) (c : 4*a+14 ≤ B) (h : 4*a+14 ≤ H) (u : d ≤ 4*k+4) :
    Thin.Ready.Price δ N H a M d ≤ envelope δ N H M B k := by
  let K := quot H B k
  have v : (4*a+14)*d ≤ 4*(H*K)+4*(H*H) := by
    calc
      _ ≤ (4*a+14)*(4*k+4) := Nat.mul_le_mul_left _ u
      _ = 4*((4*a+14)*k)+4*(4*a+14) := by ring
      _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_left 4 (adjusted s.large c))
        (Nat.mul_le_mul_left 4 (h.trans (Nat.le_mul_of_pos_right H s.large)))
  have z : (4*(a:ℝ)+14)*d ≤ 4*((H:ℝ)*K)+4*((H:ℝ)*H) := by exact_mod_cast v
  have g := s.tally (k:=K) (Q:=0) dt
  have j := s.pay_N (k:=K) (Q:=0) dt
  have w := (s.base (k:=K) (Q:=0)).trans (expand dt)
  have p := (event (N:=N) (H:=H) (M:=M) (k:=K) (Q:=0)).trans (expand dt)
  have x := mul_le_mul_of_nonneg_left z (Nat.cast_nonneg (α:=ℝ) N)
  have o : cap δ N H M K 0 ≤ envelope δ N H M B k := by
    simpa using s.envelope_cap dt (K:=k) (B:=B) le_rfl (Nat.zero_le (quot H B 0))
  refine le_trans ?_ o
  apply allot (C:=20) _ (by norm_num)
  unfold Thin.Ready.Price Thin.budget
  push_cast
  linarith only [g,j,s.plan.room,s.plan.N_one,w,p,x]

end Shape
end NR15.Flag.StaticCost
