import NR53.DepthInitScan
import NR53.SquareBatch

/-! The cap for the clock is linear in the matrix area and in the initial root count multiplied by height. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys.Uncut.Timeline.Track
open Finset Skew Skew.Hubs Front Front.Look Bands BranchOrder Alarm.Segments
open Alarm hiding range
variable {F : Type} [Field F] [DecidableEq F] {a : Track F} {p : Relay.Scan F}
variable {j i k l r c d : ℕ} {b : Bool}
variable {U₀ H₀ : Type} [Fintype U₀] {D₀ : Family F (Fin a.wide) U₀}
  {R₀ : Hubs D₀ H₀} {W₀ : H₀ → Wedge.FamilyOut F (Fin a.wide)}
  {z : Cabinet F}
open Alarm.Segments
open Alarm.Renumber
variable {x : Relay.Book} {y : Relay.Data} {q : Scanner F}
variable {π : Relay.Scan F} {γ : Device F} {J : Issuer F} {δ : ℝ}
variable {I : Type*} {A : I → Track F} {D S : I → ℕ} {T : I → ℝ}
open Held.Online.Flex SparseKeys
variable {n t m u : ℕ} {B : PriorityTree.Board} {f g : Mem ℕ} {e : Series}
open Held.Online.Flex.Mass
open Held.Online
open Alarm.Pilot (fetch)
variable {L : ℕ}
open Held.Online.Sweep
open BranchOrder

def storageArea (a : Track F) :=
  a.boardVolume + a.high*Cruise.initialMass a

def storageLog (a : Track F) :=
  logFactor (a.high+a.cols+Cruise.initialMass a+1) + 1

theorem large_enough (v : a.Sound) :
    a.wide+1 ≤ a.storageArea ∧ Cruise.initialMass a ≤ a.storageArea ∧
    a.high*a.cols ≤ a.storageArea := by
  have h : 0 < a.high := by have := v.fit.rows;omega
  have e := a.board_large
  have p := Nat.le_mul_of_pos_left a.cols h
  have q := Nat.le_mul_of_pos_left (Cruise.initialMass a) h
  have b := v.fit.cols
  unfold storageArea;omega

theorem time_dense (v : a.Sound) :
    a.stops ≤ 2*Cruise.initialMass a+2*(a.high*a.cols) := by
  obtain ⟨p,c,e⟩ := Relay.engine F
  apply (Cruise.test_tally v e).trans
  unfold Cruise.durationLimit
  have u : 16*a.top+23 ≤ 2*a.high := by have := v.fit.rows;omega
  have h := Nat.mul_le_mul u v.fit.cols
  linarith only [h,Nat.zero_le a.top]

theorem clock_storage (v : a.Sound) :
    a.clockArea ≤ 3*a.storageArea*a.storageLog := by
  have e : a.top+1 ≤ a.high := by have := v.fit.rows;omega
  have t := Nat.mul_le_mul_right a.window (time_dense v)
  have f := v.fit.live
  have q : a.window ≤ a.high := (Nat.le_mul_of_pos_left _ f).trans v.fit.side
  have w := Nat.mul_le_mul_right (Cruise.initialMass a) q
  have h := Nat.mul_le_mul_right (Cruise.initialMass a) e
  have g : a.high*a.cols*a.window ≤ a.boardVolume :=
    (Nat.mul_comm ..).le.trans (Nat.mul_le_mul_right _ ((Nat.le_add_right ..).trans (Nat.le_add_right ..)))
  have l : logFactor a.cols ≤ a.storageLog :=
    (logFactor_mono (show a.cols ≤ a.high+a.cols+Cruise.initialMass a+1 by omega)).trans
      (Nat.le_succ _)
  refine Nat.mul_le_mul ?_ l
  unfold storageArea
  linarith only [t,w,h,g]

/-! The additive control and initial sorting charges share the volume of the sparse numerical matrix algorithm. -/
def storageBill (a : Track F) (δ : ℝ) :=
  Windows.Pending.scale δ a.window * ((a.storageArea*a.storageLog:ℕ):ℝ)

theorem init_storage (v : a.Sound) :
    a.clockBuild a.depthLimit ≤ 3*a.storageArea*a.storageLog := by
  obtain ⟨_,l,h⟩ := large_enough v
  have u := depth_bound v
  have g : logFactor a.cols + logFactor (a.depthLimit + 1) ≤ 2*a.storageLog := by
    have g := logFactor_mono (show a.cols ≤ a.high+a.cols+Cruise.initialMass a+1 by omega)
    have t := logFactor_mono (show a.depthLimit+1 ≤ a.high+a.cols+Cruise.initialMass a+1 by omega)
    unfold storageLog;omega
  have y := Nat.mul_le_mul h g
  have q := Nat.le_mul_of_pos_right a.storageArea (show 0 < a.storageLog from Nat.succ_pos _)
  unfold clockBuild
  linarith only [u,l,y,q]

theorem board_storage (v : a.Sound) :
    a.boardUnits ≤ a.storageArea*a.storageLog := by
  have q : a.top+1+(a.wide+1) ≤ a.high+a.cols+Cruise.initialMass a+1 := by
    have := v.fit.cols;have := v.fit.rows;omega
  have t : a.boardVolume + Cruise.initialMass a ≤ a.storageArea :=
    Nat.add_le_add le_rfl (Nat.le_mul_of_pos_left _ (by have := v.fit.rows;omega))
  rw [Nat.mul_comm]
  exact Nat.mul_le_mul (Nat.succ_le_succ (logFactor_mono q)) t

theorem storage_base (v : a.Sound) (e : 0 ≤ δ) :
    ((a.storageArea*a.storageLog:ℕ):ℝ) ≤ a.storageBill δ :=
  le_mul_of_one_le_left (Nat.cast_nonneg _) (Windows.Pending.one_scale e v.fit.live)

theorem core_storage (v : a.Sound) (e : 0 ≤ δ) :
    a.coreCost δ a.depthLimit ≤ 7*a.storageBill δ := by
  have h : a.boardCost δ ≤ a.storageBill δ :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (board_storage v))
      (zero_le_one.trans (Windows.Pending.one_scale e v.fit.live))
  have g : (a.streamCost a.depthLimit:ℝ) ≤ 6*((a.storageArea*a.storageLog:ℕ):ℝ) := by
    have b := init_storage v
    have c := clock_storage v
    have r : a.streamCost a.depthLimit ≤ 6*(a.storageArea*a.storageLog) := by
      unfold streamCost;linarith only [b,c]
    exact_mod_cast r
  have q := storage_base v e
  unfold coreCost;linarith only [h,g,q]

/-! Total cost of the numerical calls starts with the program that computes the maximum depth and retains the launch. -/
structure Routines (F : Type) [Field F] [DecidableEq F] where
  setup : Code F (Launch F) (Warm F)
  step : EventCode F
  retreat : BoardCode F
  finish : ExitCode F
  cell : ViewCode F

/-! With an integer square-root buffer the sparse storage estimate has the desired three-halves exponent for the numerical part. -/
def logicalWidth (a : Track F) := a.cols + Cruise.initialMass a

def rootBill (a : Track F) (δ : ℝ) :=
  (a.logicalWidth:ℝ) * (a.high:ℝ)^((3:ℝ)/2+δ) * a.storageLog

theorem window_factor (v : a.Sound) (e : a.window = a.high.sqrt) :
    a.window + a.high / a.window + 1 ≤ 6*a.window := by
  have l := v.fit.live
  have b := Ordinary.Route.SquareRoot.lower (r:=a.high) (by have := v.fit.rows;omega)
  rw [← e,pow_two,← Nat.mul_assoc] at b
  have y := Nat.div_le_div_right b (c:=a.window)
  rw [Nat.mul_div_cancel _ l] at y
  omega

theorem root_volume (v : a.Sound) (e : a.window = a.high.sqrt) :
    a.storageArea ≤ 6*a.window*a.high*a.logicalWidth := by
  have x := Nat.mul_le_mul_right (a.high*a.cols) (window_factor v e)
  have b := Nat.le_mul_of_pos_left (a.high*Cruise.initialMass a)
    (show 0 < 6*a.window by have := v.fit.live;omega)
  unfold storageArea boardVolume logicalWidth
  linarith only [x,b]

theorem root_power (v : a.Sound) (δ : ℝ) :
    (a.high:ℝ)^((3:ℝ)/2+δ) = (a.high:ℝ)^δ * (Real.sqrt a.high * a.high) := by
  have l : 0 < a.high := by have := v.fit.rows;omega
  have h : (0:ℝ) < a.high := by positivity
  rw [Real.sqrt_eq_rpow,show (3:ℝ)/2+δ = δ + (1/2+1) by ring,Real.rpow_add h,
    Real.rpow_add h,Real.rpow_one]

theorem root_cost (v : a.Sound) (e : a.window = a.high.sqrt) (g : 0 ≤ δ) :
    a.storageBill δ ≤ 6*a.rootBill δ := by
  have l := Real.rpow_le_rpow (by positivity : (0:ℝ) ≤ ((a.window*a.window:ℕ):ℝ))
    (Nat.cast_le.mpr v.fit.side) g
  have q := Nat.cast_le (α:=ℝ) |>.mpr (root_volume v e)
  have b : (a.window:ℝ) ≤ Real.sqrt a.high := e ▸ Ordinary.Route.SquareRoot.sqrt_le _
  push_cast at q
  have y := q.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left b (by norm_num : (0:ℝ) ≤ 6)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
  unfold storageBill rootBill Windows.Pending.scale
  rw [Nat.cast_mul a.storageArea,root_power v]
  refine (mul_le_mul l (mul_le_mul_of_nonneg_right y (Nat.cast_nonneg a.storageLog))
    (by positivity) (by positivity)).trans_eq ?_
  ring

/-! P.19 numerical bound for a square-root window. The local controller supplies sparse edits and its query-generation cost remains explicit. -/
def p19Rate (a : Track F) (δ : ℝ) (Q : ℕ) :=
  a.rootBill δ + (Q:ℝ)*Real.sqrt a.high

theorem rate_root (v : a.Sound) (h : a.window = a.high.sqrt) (e : 0 ≤ δ) (Q : ℕ) :
    a.storageBill δ + Q*(a.window:ℝ) ≤ 6*a.p19Rate δ Q := by
  have b : (a.window:ℝ) ≤ Real.sqrt a.high := h ▸ Ordinary.Route.SquareRoot.sqrt_le _
  have y := mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α:=ℝ) Q)
  unfold p19Rate
  linarith only [y,root_cost v h e,show 0 ≤ (Q:ℝ)*Real.sqrt a.high by positivity]

/-! When the initial positive records fit the ambient span, the numerical bill is linear in this span. -/
def fullRate (δ : ℝ) (K N Q : ℕ) :=
  (N:ℝ)*(K:ℝ)^((3:ℝ)/2+δ)*((logFactor (12*N+1):ℝ)+1) + (Q:ℝ)*Real.sqrt K

theorem full_rate (a : Track F) (l : a.cols ≤ n) (b : Cruise.initialMass a ≤ 10*n)
    (v : a.Sound) (δ : ℝ) (Q : ℕ) :
    a.p19Rate δ Q ≤ 11*fullRate δ a.high n Q := by
  have e : (a.logicalWidth:ℝ) ≤ 11*n := by
    exact_mod_cast (show a.logicalWidth ≤ 11*n by unfold logicalWidth;omega)
  have m : (a.storageLog:ℝ) ≤ (logFactor (12*n+1):ℝ)+1 := by
    have u := v.fit.fit
    have r := logFactor_mono
      (show a.high+a.cols+Cruise.initialMass a+1 ≤ 12*n+1 by omega)
    unfold storageLog
    exact_mod_cast (Nat.succ_le_succ r)
  have g := mul_le_mul_of_nonneg_right e
    (by positivity : (0:ℝ) ≤ (a.high:ℝ)^((3:ℝ)/2+δ))
  have y := mul_le_mul g m (by positivity) (by positivity)
  unfold p19Rate rootBill fullRate
  linarith only [y,show (0:ℝ) ≤ Q*Real.sqrt a.high by positivity]

end NR53.Phys.Uncut.Timeline.Track
