import NR15.Flag.PushFunds
import NR15.Root.MdSnowPay
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 750000
set_option maxRecDepth 4096
noncomputable section
namespace NR15.Stairs.Lift
open NR53 NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested
open NR53.Wedge.Spin.Deferred.Nested.Cut NR53.Wedge.Spin.Deferred.Ledger
open NR15 NR15.Root NR15.Root.Cargo NR15.Root.Mid NR15.Flag.StaticCost
open NR53.Repair.Actual.Middle.Veil.Pinnacle.Express.Ledger (L rich logarithm)
open Finset
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {Λ : ι → ℝ} {δ : ℝ}
    {n p r d N H a b M m t B v x : ℕ}


variable {y : Lens.Parcel F} {z : Lens.Request F}

theorem toll (dt : 0 < δ) (sh : Shape N H M)
    (u : y.n ≤ N) (w : Compact.Size y.scope.bits y.n ≤ H*H) (w' : y.scope.depth ≤ N) :
    y.scope.toll ≤ envelope δ N H M B 0 := by
  have e := sh.plan.N_one
  have a : (y.scope.width:ℝ) ≤ N := by exact_mod_cast u
  have b : (y.scope.depth:ℝ) ≤ N := by exact_mod_cast w'
  have l : (logFactor y.scope.depth:ℝ) ≤ L N :=
    le_trans (by simp) (logarithm (m:=y.scope.depth) (by omega))
  have r : (y.scope.rows.1:ℝ) ≤ H*H := by
    exact_mod_cast ((rows y.scope.bits y.n).trans w)
  have k : y.scope.stretch ≤ 3*(N:ℝ) := by unfold Lens.stretch;linarith
  have j : (y.scope.rows.1:ℝ)+1 ≤ 2*(H*H:ℝ) := by
    have : (1:ℝ) ≤ H*H := by rw [←sq];exact sh.plan.height2
    linarith
  unfold Lens.toll Lens.money
  calc
    _ ≤ 3*(N:ℝ)*(2*(H*H:ℝ))*L N := by gcongr
    _ = 6*((N:ℝ)*H^2*L N) := by ring
    _ ≤ 16*((N:ℝ)*H^2*L N) := by have := rich N;unfold L;gcongr;norm_num
    _ ≤ _ := total dt sh

theorem fee (dt : 0 < δ) (sh : Shape N H M) (u : y.n ≤ N)
    (w : Compact.Size y.scope.bits y.n + y.D.1 + 1 ≤ H*H) (w' : y.scope.depth ≤ N) :
    Lens.Parcel.Fee y (envelope δ N H M B 0) := by
  have e := sh.plan.N_one
  have a : (y.n:ℝ) ≤ N := by exact_mod_cast u
  have b : (y.D.1:ℝ)+1 ≤ H^2 := by rw [sq];exact_mod_cast (show y.D.1+1 ≤ H*H by omega)
  have g := toll (B:=B) dt sh (y:=y) u (by omega) w'
  refine ⟨g,room dt sh u (by omega),?_,?_⟩
  · have k : (H:ℝ)^2 ≤ (N:ℝ) := by rw [sq];exact_mod_cast sh.room
    exact b.trans (k.trans ((sh.bounds dt).width.trans (sh.envelope_base dt)))
  have d : (y.D.1:ℝ) ≤ H^2 := by linarith
  have k : (y.n:ℝ)+1 ≤ 16*N := by linarith
  calc
    _ ≤ H^2*(16*N:ℝ) := by gcongr
    _ = 16*((N:ℝ)*H^2) := by ring
    _ ≤ _ := loose dt sh

theorem rate (dt : 0 < δ) (sh : Shape z.N z.H z.M) (hm : 1 ≤ z.m) (hm₁ : z.m ≤ z.M)
    (u : z.n ≤ z.N)
    (w : Compact.Size z.bits z.n + z.2.D.1 + 1 ≤ z.H*z.H)
    (w' : z.2.scope.depth ≤ z.N) :
    Lens.Request.Cost z δ (envelope δ z.N z.H z.M B 0) :=
  ⟨fee (y:=z.2) dt sh u w w', sh.envelope_idle dt, feeSmall dt sh hm hm₁,
    (sh.bounds dt).road.trans (sh.envelope_base dt)⟩

end NR15.Stairs.Lift

