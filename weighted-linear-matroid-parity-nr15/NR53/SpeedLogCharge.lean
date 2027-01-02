import NR53.BranchZoneStep
import NR53.SpeedCutsCount
import NR53.EditCountTotal
import NR53.SpeedRunExecute

/-! Consecutive rate lists on the actual movement trace, with a single initial permutation used on the whole column side. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Phys.Uncut.Timeline.Track
open Finset Skew Skew.Hubs Front Front.Look Bands BranchOrder Alarm.Segments
open Alarm hiding range
variable {F : Type} [Field F] [DecidableEq F] {a : Track F} {p : Relay.Scan F}
variable {j i k l r c d : ℕ} {b : Bool}
variable {U₀ H₀ : Type} [Fintype U₀] {D₀ : Family F (Fin a.wide) U₀}
  {R₀ : Hubs D₀ H₀} {W₀ : H₀ → Wedge.FamilyOut F (Fin a.wide)}
  {z : Cabinet F}

def tuned (a : Track F) (d j : ℕ) : Axis := fun b =>
  if b then rowsAt (a.states j) else profile a.start a.wide d (a.states j)

def previous (a : Track F) (d : ℕ) : ℕ → Axis
  | 0 => fun _ _ => 0
  | j+1 => a.tuned d j

def schedules (a : Track F) (d j : ℕ) (b : Bool) :=
  cuts (if b then a.top+1 else a.wide) (a.previous d j b) (a.tuned d j b)

def speedCount (a : Track F) (d j : ℕ) :=
  (a.schedules d j false).card + (a.schedules d j true).card

def preparedOrder (a : Track F) (d : ℕ) := Short (BranchOrder.chart a.wide a.start) d

theorem speed_initial (a : Track F) (d : ℕ) : a.speedCount d 0 ≤ a.wide+(a.top+1) :=
  Nat.add_le_add Alarm.Segments.bounded Alarm.Segments.bounded

theorem speed_next (a : Track F) (d j : ℕ) :
    a.speedCount d (j+1) = sections a.start a.wide d (a.states j) := by
  unfold speedCount schedules tuned previous
  rw [state_next];rfl

theorem speed_window (v : a.Sound) (h : a.preparedOrder d)
    (q : Look R₀ z W₀) (o : Bands.Ordered a.wide z) (y : q.Static a.start)
    (u : z = a.states j) (b : j+k < a.stops) :
    (∑ i ∈ range k, a.speedCount d (j+i+1)) ≤ q.motionFund+2*k := by
  induction k generalizing U₀ H₀ D₀ R₀ W₀ z j with
  | zero => simp
  | succ k ih =>
    subst z
    have g : j+1 < a.stops := by omega
    have r : 0 < leftTime (a.states (j+1)) := positive_steps v.script _ g
    rw [state_next] at r
    obtain ⟨w⟩ := q.next.inspect r
    have m : (a.states j).1.1.1.1.1.2 = a.start.1.1.1.1.1.2 := congrArg Prod.snd (dims _ _)
    have s := ih w (o.hop q) (q.static_next w y v.order) (state_next a j).symm (by omega)
    have t := q.motion_step w v.order o m (m ▸ q.state.root.data.bound) y h
    rw [sum_range_succ']
    simp only [Nat.add_zero,← Nat.add_assoc,show ∀ i, j+i+1 = j+1+i by intros;omega] at *
    rw [speed_next a d j]
    omega

/-! Total number of point and interval requests at every event, including the initial idle-to-running transition. The mass enters linearly times the row dimension. -/
def speedCap (a : Track F) := 256 * (a.top+1) * (Cruise.initialMass a+a.wide+1)

theorem speed_total (v : a.Sound) (e : Relay.Performs p c) (h : a.preparedOrder d) :
    ∑ i ∈ range a.stops, a.speedCount d i ≤ a.speedCap := by
  rcases Nat.eq_zero_or_pos a.stops with g|g
  · rw [g,sum_range_zero];exact Nat.zero_le _
  obtain ⟨U,H,r,D,R,W,⟨q⟩⟩ := Cruise.covers v (j:=0) g
  have w := speed_window v h q v.order q.static_begin (j:=0) rfl (k:=a.stops-1) (by omega)
  simp only [Nat.zero_add] at w
  have z := (Cruise.totals e v).2
  have s : q.motionFund ≤ (13*a.top+4)*(2*Cruise.initialMass a+7*a.wide) +
      8*(2*Cruise.initialMass a+a.wide) + 2*(a.wide*(16*a.top+16)) :=
    Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ q.pulseBase_le)
      (Nat.mul_le_mul_left _ q.due_sum_bound)) (Nat.mul_le_mul_left _ (Nat.sub_le ..))
  rw [show a.stops = a.stops-1+1 by omega]
  rw [sum_range_succ']
  apply (Nat.add_le_add w (speed_initial a d)).trans
  refine (Nat.add_le_add (Nat.add_le_add s (Nat.mul_le_mul_left _
    ((Nat.sub_le _ _).trans z))) le_rfl).trans ?_
  unfold speedCap
  nlinarith [Nat.zero_le (a.top*a.wide),Nat.zero_le (a.top*Cruise.initialMass a)]

/-! A column permutation and its inverse, with the whole row side fixed. The virtual last row is a separate coordinate. -/
section
open Alarm.Segments

def atSource (a : Track F) (d : ℕ) (b : Bool) (i : ℕ) :=
  if b then i else undo (BranchOrder.chart a.wide a.start) d i

def slotOf (a : Track F) (d : ℕ) (b : Bool) (i : ℕ) :=
  if b then i else BranchOrder.ranks (BranchOrder.chart a.wide a.start) d i

theorem dial_count (v : a.Sound) (b : Bool) :
    sources (dial a.start) b = if b then a.top+1 else a.wide := by
  cases b
  · obtain ⟨U,H,r,D,R,W,q⟩ := v.base
    exact q.root.data.length
  rfl

theorem at_limit (v : a.Sound) (h : a.preparedOrder d) (l : i < sources (dial a.start) b) :
    a.atSource d b i < sources (dial a.start) b ∧ a.slotOf d b (a.atSource d b i) = i := by
  cases b
  · rw [dial_count v] at l ⊢
    exact BranchOrder.inverse h l
  exact ⟨l,rfl⟩

theorem slot_limit (v : a.Sound) (h : a.preparedOrder d) (l : i < sources (dial a.start) b) :
    a.slotOf d b i < sources (dial a.start) b ∧ a.atSource d b (a.slotOf d b i) = i := by
  cases b
  · rw [dial_count v] at l ⊢
    exact ⟨(BranchOrder.rank_perm h).2 i l,BranchOrder.undone h l⟩
  exact ⟨l,rfl⟩

theorem at_inj (v : a.Sound) (h : a.preparedOrder d) (l : i < sources (dial a.start) b)
    (u : j < sources (dial a.start) b) (e : a.atSource d b i = a.atSource d b j) : i = j :=
  (at_limit v h l).2.symm.trans ((congrArg (a.slotOf d b) e).trans (at_limit v h u).2)

theorem current_eq (a : Track F) (d j : ℕ) (b : Bool) (i : ℕ) :
    a.tuned d j b i = frontSpeed (stageAt a.start j) b (a.atSource d b i) := by
  cases b <;> rfl

theorem current_rates (a : Track F) (d j : ℕ) : Speeds (dial a.start) (a.tuned d j) := by
  intro b i _
  rw [current_eq];exact Relay.always_rate ..

theorem old_eq (v : a.Sound) (h : a.preparedOrder d) (l : i < sources (dial a.start) b) :
    a.previous d j b i = Alarm.side (heldAt a.start j) b (a.atSource d b i) := by
  cases j with
  | zero => cases b <;> rfl
  | succ j =>
    rw [previous,current_eq]
    simp only [heldAt,Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel]
    exact (Relay.block_speed stage_shape b _ (at_limit v h l).1).symm

/-! The permutation transports singleton active changes bijectively. No candidate is charged twice by the two interval lists. -/
def registrations (a : Track F) (d j : ℕ) :=
  bothBorders (dial a.start) (a.previous d j) (a.tuned d j)

def oldCharge (a : Track F) (j : ℕ) :=
  Relay.border (dial a.start) (signals a.start j)

theorem breadth_eq (v : a.Sound) (h : a.preparedOrder d) (j : ℕ) (b : Bool) :
    breadth (dial a.start) b (a.previous d j b) (a.tuned d j b) =
      ∑ i ∈ range (sources (dial a.start) b),
        a.oldCharge (count a.start j + Relay.number (dial a.start) b i) := by
  refine sum_bij (fun i _ => a.atSource d b i) ?_ ?_ ?_ ?_
  · intro i z;exact mem_range.mpr (at_limit v h (mem_range.mp z)).1
  · intro i u k y;exact at_inj v h (mem_range.mp u) (mem_range.mp y)
  · intro i z
    obtain ⟨y,l⟩ := slot_limit v h (mem_range.mp z)
    exact ⟨_,mem_range.mpr y,l⟩
  intro i z
  have y := (at_limit v h (mem_range.mp z)).1
  have g : Relay.number (dial a.start) b (a.atSource d b i) < period a.start :=
    Nat.lt_succ_of_lt (Relay.number_lt y)
  rw [oldCharge,(at_tick g).1,Relay.change_at stage_shape y,old_eq v h (mem_range.mp z),current_eq];rfl

theorem local_register (v : a.Sound) (h : a.preparedOrder d) (j : ℕ) :
    a.registrations d j ≤ partSum a.oldCharge (j * period a.start) (period a.start) := by
  rw [registrations,bothBorders,breadth_eq v h,breadth_eq v h,partSum,Nat.mul_comm j]
  rw [show period a.start = Alarm.rows (dial a.start)+Alarm.cols (dial a.start)+1 from rfl,
    sum_range_succ,sum_range_add]
  exact Nat.le_add_right .. 

theorem total_register (v : a.Sound) (h : a.preparedOrder d) :
    ∑ j ∈ range a.stops, a.registrations d j ≤ 1728*(a.high*a.cols) := by
  apply (sum_le_sum (fun j _ => local_register v h j)).trans
  rw [sum_parts,Nat.mul_comm]
  exact Cruise.border_total v

/-! The time for the two side lists summed on all stops. No factor of the full width is charged at a reset. -/
def tuneFee (a : Track F) (d j : ℕ) :=
  spend (dial a.start) (a.previous d j) (a.tuned d j)

def tuneCap (a : Track F) :=
  a.stops*2 + (a.speedCap + 1728*(a.high*a.cols)) * (6*logFactor a.cols)

theorem tune_eq (v : a.Sound) (d j : ℕ) :
    a.tuneFee d j = 2 + (a.speedCount d j + a.registrations d j)*Relay.tariff (dial a.start) 0 := by
  simp only [tuneFee,spend,Alarm.Segments.price,speedCount,schedules,registrations,bothBorders,
    dial_count v]
  ring

theorem tune_total (v : a.Sound) (h : a.preparedOrder d) :
    ∑ j ∈ range a.stops, a.tuneFee d j ≤ a.tuneCap := by
  obtain ⟨p,c,e⟩ := Relay.engine F
  have t : Relay.tariff (dial a.start) 0 ≤ 6*logFactor a.cols := v.geometry.log
  simp only [tune_eq v,sum_add_distrib,← sum_mul,sum_const,smul_eq_mul,card_range]
  exact Nat.add_le_add le_rfl (Nat.mul_le_mul (Nat.add_le_add (speed_total v e h)
    (total_register v h)) t)

def tuneInput (a : Track F) (d j : ℕ) (x : Relay.Book) :=
  Alarm.Segments.input x (a.during j) (a.previous d j) (a.tuned d j)

def intermediate (a : Track F) (p : Relay.Scan F) (d j : ℕ) (x : Relay.Book) :=
  adjustBoth p (a.during j) x (a.previous d j) (a.tuned d j)

def beginRates (a : Track F) (d j : ℕ) (x : Relay.Book) :=
  x.1 = dial a.start ∧ ∃ y, Relay.Agree x y ∧ y.speed = a.previous d j

end

end NR53.Phys.Uncut.Timeline.Track
