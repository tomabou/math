import NR53.SpeedFlowOrder

/-! The initial tree of alarms, reordered prices and two indexing tables are computed by a single program. -/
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

section
variable {I : Type*} {A : I → Track F} {D : I → ℕ} {T : I → ℝ}

def clockFirst (a : Track F) (d : ℕ) :=
  (a.clockOrder d, a.clockStart d, Relay.empty)

theorem clock_first_paid (v : ∀ i, (A i).Sound)
    (h : ∀ i, (A i).preparedOrder (D i))
    (e : ∀ i, ((A i).clockOpening (D i):ℝ) ≤ T i) :
    Paid F (fun i => (A i).startInput (D i)) (fun i => (A i).clockFirst (D i)) T := by
  have w (i) : Opening (A i) (T i) :=
    ⟨v i,(Nat.cast_le.mpr (Nat.le_add_right _ _)).trans (e i)⟩
  have b := Opening.funds w
  have y := clock_order_paid h b e
  have x := Paid.input (a:=fun i => (A i).startInput (D i)) (F:=F) (T:=T)
  have r := x.fst.seq (Opening.prepare_bank w)
  have g := ignite_paid r y.snd.snd b
    (fun i => (Nat.cast_le.mpr (v i).geometry.cols).trans (w i).sizes.2.1)
    (fun i => (w i).sizes.2.2)
  have f := (Fixed.num (F:=F) (X:=StartPort F) 0).pair ((Fixed.int 0).pair fixed_nil)
  exact y.pair (g.pair (f.paid _ b))

end

/-! The physical expense is linear in the number of stops and in the matrix area; no factor of the full width is paid at each stop. -/
def clockArea (a : Track F) :=
  ((a.high*a.cols+a.stops)*a.window + (a.top+1)*Cruise.initialMass a)*logFactor a.cols

theorem clock_price_bound (v : a.Sound) :
    a.clockPrice ≤ 8*a.window*logFactor a.cols := by
  have b := v.geometry.log
  have w := Nat.le_mul_of_pos_right a.window (logFactor_pos a.cols)
  have l := Nat.le_mul_of_pos_left (logFactor a.cols) v.fit.live
  change overhead (initial a.start).1.1 (initial a.start).1.2.1 + 2*a.window ≤ _
  rw [Nat.mul_assoc 8];omega

theorem clock_size_bound (v : a.Sound) :
    a.speedCap ≤ 256*((a.top+1)*Cruise.initialMass a + a.high*a.cols) := by
  have b : a.top+1 ≤ a.high := by have := v.fit.rows;omega
  rw [speedCap,Nat.mul_assoc 256,add_assoc, Nat.mul_add]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add le_rfl (Nat.mul_le_mul b v.fit.cols))

theorem tune_cap_bound (v : a.Sound) : a.tuneCap ≤ 12000*a.clockArea := by
  have h : (a.speedCap+1728*(a.high*a.cols)) ≤
      1984*((a.high*a.cols+a.stops)*a.window+(a.top+1)*Cruise.initialMass a) := by
    have := clock_size_bound v
    have := Nat.le_mul_of_pos_right (a.high*a.cols+a.stops) v.fit.live
    omega
  have l : a.stops ≤ a.clockArea := by
    unfold clockArea
    exact (Nat.le_add_left ..).trans ((Nat.le_mul_of_pos_right _ v.fit.live).trans
      ((Nat.le_add_right ..).trans (Nat.le_mul_of_pos_right _ (logFactor_pos _))))
  have r := Nat.mul_le_mul_right (6*logFactor a.cols) h
  rw [show ∀ x, 1984*x*(6*logFactor a.cols) = 11904*(x*logFactor a.cols) by intro x;ring] at r
  change _ ≤ 11904*a.clockArea at r
  unfold tuneCap
  omega

theorem clock_ceiling_bound (v : a.Sound) : a.clockCeiling ≤ 26000*a.clockArea := by
  have s := Nat.le_mul_of_pos_right (a.high*a.cols+a.stops) v.fit.live
  have l : a.stops ≤ a.clockArea := by
    unfold clockArea
    exact (Nat.le_add_left ..).trans (s.trans
      ((Nat.le_add_right ..).trans (Nat.le_mul_of_pos_right _ (logFactor_pos _))))
  have b := Nat.mul_le_mul (show 1728*(a.high*a.cols)+a.stops ≤
    1728*(a.high*a.cols+a.stops) by omega) (clock_price_bound v)
  have e : (1728*(a.high*a.cols)+a.stops)*a.clockPrice ≤ 13824*a.clockArea := by
    refine b.trans ?_
    unfold clockArea
    rw [Nat.add_mul ( (a.high*a.cols+a.stops)*a.window),Nat.mul_add 13824]
    apply le_trans _ (Nat.le_add_right _ _);exact le_of_eq (by ring)
  have := tune_cap_bound v
  unfold clockCeiling
  omega

/-! The one-time cost of the order, both inverse tables and the two clock trees is bounded by the rectangular area and the depth limit. -/
def clockBuild (a : Track F) (d : ℕ) :=
  a.high*a.cols*(logFactor a.cols + logFactor (d+1)) + d

theorem clock_opening_bound (v : a.Sound) (d : ℕ) :
    a.clockOpening d ≤ 70*a.clockBuild d := by
  have h : a.top+1 ≤ a.high := by have := v.fit.rows;omega
  have g : a.cols ≤ a.high*a.cols :=
    Nat.le_mul_of_pos_left _ (by omega)
  have c := v.fit.cols
  have f := v.fit.fit
  have l := Nat.le_mul_of_pos_right (a.high*a.cols) (logFactor_pos a.cols)
  have t := v.geometry.init
  rw [Nat.mul_assoc 60] at t
  have r := Nat.mul_le_mul_right (logFactor (d+1)) (Nat.mul_le_mul c h)
  rw [Nat.mul_comm a.cols a.high,Nat.mul_assoc (a.wide+1)] at r
  change a.high+a.cols+setupTime (initial a.start).1.1 (initial a.start).1.2.1 +
    ((a.wide+1)*((a.top+1)*logFactor (d+1))+a.wide+(d+1+1)+(a.top+a.top+1)) ≤ _
  rw [clockBuild,Nat.mul_add (a.high*a.cols)]
  omega

/-! Initialization and all clock actions from the physical command streams. No choice of cost or state is exposed to a caller. -/
def streamCost (a : Track F) (d : ℕ) := a.clockBuild d + a.clockArea

end NR53.Phys.Uncut.Timeline.Track
