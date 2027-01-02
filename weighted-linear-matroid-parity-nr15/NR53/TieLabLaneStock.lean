import NR53.TieLabLaneDeparture
import NR53.TieLabLaneBound
import NR53.LapwingOuterWeights

/-! Read leaf prices in the new compressed surface. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Outer
open Finset Snapshot Phase Substitute.Pool Packing
open NR53.Interval
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {x : Launch.Task F} {c : Fin x.1.pairs → ℤ}
  {u N M k : ℕ} {δ P R C : ℝ}
open Ordinary Recovery.Extract Renew
open Phys.Uncut
variable {B : Board F} {d : Reader F}
variable (y : Trip F) (v : I → Trip F) (p : 0 < δ)

section

include p

set_option maxHeartbeats 550000 in
theorem pay_limited :
    Paid F (fun i => (v i).limited) (fun i => Restart.limited (v i).stub)
      (fun i => (v i).cap δ) := by
  have b := trip_budget v (δ:=δ)
  have u := Paid.input (F:=F) (a:=fun i => (v i).limited) (T:=fun i => (v i).cap δ)
  have j := u.fst.fst.fst
  have a := u.fst.snd
  have n := u.snd.fst.fst.fst.fst.fst
  have w (i) : (width (v i).first:ℝ) ≤ (v i).cap δ :=
    (Nat.cast_le.mpr ((v i).first_bounds.2.trans (v i).width_le)).trans ((v i).cap_N p)
  have z := u.snd.seq (Window.paid_leaf _ b w)
  exact u.snd.pair (((j.snd.pair (j.fst.pair n)).pair
    (a.snd.snd.pair (a.fst.pair a.fst))).pair (a.snd.fst.fst.pair z))

end

/-! The arrival pivot uses the same moved tree as the dynamic search. -/
section

def Trip.atPoint := (Feed.thin y.target,y.slot)
def Trip.plainAt := (y.setting,Feed.thin y.target)

theorem Trip.target_height :
    height y.target ≤ y.N :=
  (Feed.stationary y.landed).2.1.trans
    (y.first_bounds.1.trans (y.height_le.trans y.scope.total))

include p
theorem pay_point :
    Paced F (fun i => (v i).limited) (fun i => (v i).atPoint)
      (fun i => (v i).cap δ) (fun i => (v i).pause) := by
  have z := fun i => (v i).printer p
  have b := fun i => (z i).supported
  have q := Restart.control_snapshot p (fun i => (v i).stub)
    (fun i => (b i).ready) (fun i => (b i).runs) (fun i => (b i).valid)
  have a := (Paid.input (F:=F) (a:=fun i => (v i).limited)
    (T:=fun i => (v i).cap δ)).fst.snd.fst.paced (fun i => (v i).pause)
  have k := (pay_limited v p).into
    ((q.cap (fun i => (z i).depth)).grow 41020 (fun i => by
      norm_num only [Nat.cast_ofNat]
      exact (z i).charge.trans (mul_le_mul_of_nonneg_left Guard.at_least (by norm_num))))
  exact (a.pair k.fst).pair k.snd

end

/-! Compose the entry and sparse-directory computation with the movement. -/
section

theorem pay_bare_small (a : I → Settings) (s : I → State F)
    {T : I → ℝ} (b : Budget T) (g : ∀ i, (height (s i):ℝ) ≤ T i)
    (q : ∀ i, ((a i).1.2:ℝ) ≤ T i) :
    Paid F (fun i => (a i,Feed.thin (s i))) (fun i => small (a i) (s i)) T := by
  let f := fun i => (a i,Feed.thin (s i))
  exact (Feed.fixed_bare.paid f b).seq
    (pay_small (x:=fun i => Feed.bare (f i)) b g q)

include p

theorem pay_focus :
    Paid F (fun i => (v i).plainAt) (fun i => (v i).focus) (fun i => (v i).cap δ) :=
  pay_bare_small (fun i => (v i).setting) (fun i => (v i).target) (trip_budget v)
    (fun i => (Nat.cast_le.mpr (v i).target_height).trans ((v i).cap_N p))
    (fun i => (v i).cap_p p)

theorem pay_entry :
    Paced F (fun i => (v i).limited) (fun i => (v i).entry)
      (fun i => (v i).cap δ) (fun i => (v i).pause) := by
  let a := fun i => (v i).limited
  have t := ((Fixed.bit true).paid a (trip_budget v (δ:=δ)) (F:=F)).paced
    (fun i => (v i).pause)
  have s := (Paced.input (F:=F) (a:=a) (T:=fun i => (v i).cap δ)
    (Q:=fun i => (v i).pause)).fst.fst
  have h := pay_point v p
  have f := (s.pair h.fst).thenPaid (pay_focus v p)
  exact t.pair ((f.pair h.fst).pair h.snd)

theorem pay_visit :
    Paced F (fun i => (v i).incoming) (fun i => ((v i).trace.1,(v i).entry))
      (fun i => (v i).due δ) (fun i => (v i).pause) := by
  have t := pay_arrival v p
  exact t.fst.pair (t.snd.seq ((pay_entry v p).mono (fun i => (v i).due_left δ)))

end

/-! The complete paid side-band transition from one displayed board to the next. -/
section
variable (e : Guard.Kit F δ) (h : ∀ i, (v i).side)

set_option maxHeartbeats 700000 in
theorem pay_regular :
    Paced F (fun i => (v i).incoming) (fun i => display ((v i).result e (h i)))
      (fun i => (v i).ordinaryTime e (h i)) (fun i => (v i).pause) := by
  let d := fun i => e.done ((v i).point (h i))
  have a := (pay_visit v e.pos).mono (fun i => (v i).ordinary_left e (h i))
  have b := (a.snd.seq (pay_normal v e h)).snd.fst
  have r := a.snd.snd.fst.fst.fst.fst
  have t := r.pair (a.fst.pair (b.fst.snd.snd.fst.pair b.snd))
  exact t.thenPaid ((pay_close v e.pos (fun i => Guard.state (d i))
    (fun i => (d i).2.1.1.1)).mono
    (fun i => ((v i).due_left δ).trans ((v i).ordinary_left e _)))

end

/-! Row and column capacities for block movement and special decoding. -/
def Trip.K := Window.height y.job y.block
def Trip.W := Window.columns y.job y.block
def Trip.large := 4*y.N

theorem Trip.short : height y.before ≤ 2*y.x.1.rows :=
  limit_height (z:=y.before) y.good.full y.good.labels y.good.ready.valid.basis

theorem Trip.block_sq : y.block*y.block ≤ y.u^12 := by
  unfold Trip.block
  split
  · rw [one_mul];exact pow_pos y.positive 12
  rw [← pow_add]
  exact Nat.pow_le_pow_right y.positive (by decide)

theorem Trip.row_short : y.x.1.rows+1 ≤ y.K := by
  unfold Trip.K Window.height
  change y.x.1.rows+1 ≤ 20*(height y.start+1)+y.x.1.rows+y.block*y.block
  omega

theorem Trip.rank_cap : y.K ≤ 4*y.u^12 := by
  have a : 14*height y.before+5 ≤ y.u^12 := y.source_room.row
  have b := y.limits.1
  have c := y.scope.space
  have l := y.scope.starts.pos
  have d := y.block_sq
  change 20*(height y.start+1)+y.x.1.rows+y.block*y.block ≤ 4*y.u^12
  omega

theorem Trip.wide_cap : y.W ≤ y.large := by
  have a := y.source_room.span
  have b := y.limits.2
  have c := y.scope.count
  have d := y.block_sq.trans y.scope.total
  change 20*(width y.start+1)+y.x.1.rows+y.block*y.block ≤ 4*y.N
  omega

/-! A stationary pivot supplies the archive seed and each of its size certificates. -/
section
open Front

theorem Trip.equipped : Window.Equipped y.job y.grid y.K y.W y.block :=
  Window.equip y.valid y.stored y.block_pos y.bounded y.preference

theorem Trip.large_enough : y.N ≤ y.large :=
  Nat.le_mul_of_pos_left _ (by decide)

theorem Trip.stock (e : 0 < δ) :
    Window.Stock y.job y.large := by
  have b := y.initialPrinter e
  have m := y.held.trans (Nat.mul_le_mul_left 10 y.large_enough)
  refine ⟨y.empty,m,fun i => ?_,fun i => (y.shallow i).trans
    (y.large_enough.trans (Nat.le_mul_of_pos_left _ (by decide)))⟩
  have h := Refill.Fast.ink_resume (y:=y.frame) b.supported.valid b.supported.ready.1 i
  refine h.trans ?_
  change 6*height y.before+2 ≤ 12*y.x.1.rows+2
  have := y.short
  omega

theorem Trip.withSeed (e : 0 < δ) :
    Window.Wide.WithSeed y.job y.seed y.K y.large := by
  have b := (y.initialPrinter e).supported
  have w := (y.limits.2.trans y.width_le).trans y.large_enough
  have a := (Restart.resumed_count y.frame).trans ((y.source.full.tenfold
    y.source.ordered).trans (Nat.mul_le_mul_left _ (y.width_le.trans y.large_enough)))
  have t : height y.before ≤ 2*y.K :=
    y.short.trans (Nat.mul_le_mul_left _ (Nat.le_of_succ_le y.row_short))
  exact ⟨Restart.Wide.seed_primitive b _,Rounds.Sweep.Wide.area_cap
    (width:=(Restart.directory y.frame).1.1.1.width) w b.ready.1.clipped.2 t a
      ((Nat.succ_pos _).trans_le y.row_short)⟩

end

/-! Block count and the variable part charged to the moved area. -/
def Trip.periods := y.block + (4*(2*y.distance)+2)/y.block

theorem Trip.live_pos : 0 < y.t := y.active
theorem Trip.distance_pos : 0 < y.distance := y.bounded.pos
theorem Trip.periods_pos : 1 ≤ y.periods := y.block_pos.trans_le (Nat.le_add_right _ _)

theorem Trip.periods_bound :
    y.periods*y.u^4 ≤ (if y.u^4 < y.t then 0 else 3*(y.u^4)^2) +
      11*(y.t*y.distance) := by
  have p := pow_pos y.positive 4
  have n := y.live_pos
  have l := y.distance_pos
  unfold Trip.periods Trip.block
  split
  next q =>
    simp only [Nat.div_one,zero_add]
    calc
      _ ≤ 11*y.distance*y.u^4 := Nat.mul_le_mul_right _ (by omega)
      _ ≤ 11*y.distance*y.t := Nat.mul_le_mul_left _ q.le
      _ = _ := by ring
  have z := Nat.div_mul_le_self (4*(2*y.distance)+2) (y.u^4)
  have w := Nat.le_mul_of_pos_left y.distance n
  have h := pow_pos p 2
  rw [add_mul,← pow_two]
  omega

/-! A single-area bound pays for every linear pass and every tree operation. -/
theorem Trip.land :
    width y.start+1 ≤ y.N ∧ height y.start+1 ≤ y.u^12 ∧
    Forest.spanTree y.ask ≤ y.u^12 ∧ y.x.1.rows+1 ≤ y.u^12 := by
  have p := y.source_room.span
  have g : 14*height y.before+5 ≤ y.u^12 := y.source_room.row
  have k := y.scope.space
  have r := y.scope.size
  have t := y.limits
  change _ ∧ _ ∧ y.x.1.rows+y.x.2.1+2 ≤ y.u^12 ∧ _
  omega

theorem Trip.work :
    Branched.work y.job ≤ 4*((y.u:ℝ)^12*y.N) := by
  obtain ⟨w,h,r,g⟩ := y.land
  have p : y.x.1.pairs ≤ y.N := by have := y.scope.count;omega
  have l : 1 ≤ y.u^12 := pow_pos y.positive _
  have z : ((y.u:ℝ)^12)*y.N = (y.u^12:ℕ)* (y.N:ℝ) := by simp
  rw [z]
  have b : Forest.spanTree y.ask ≤ y.N := r.trans y.scope.total
  have j := Nat.mul_le_mul r b
  have k := Nat.mul_le_mul h w
  have m := Nat.mul_le_mul g w
  have f := p.trans (Nat.le_mul_of_pos_left _ l)
  have a : Forest.spanTree y.ask*Forest.spanTree y.ask+y.x.1.pairs+
      ((width y.start+1)*(height y.start+1)+(width y.start+1)*(y.x.1.rows+1)) ≤
      4*(y.u^12*y.N) := by rw [Nat.mul_comm (width y.start+1),Nat.mul_comm (width y.start+1)];omega
  change ((Forest.spanTree y.ask:ℝ)*Forest.spanTree y.ask+y.x.1.pairs+
      (((width y.start:ℝ)+1)*((height y.start:ℝ)+1)+
       ((width y.start:ℝ)+1)*((y.x.1.rows:ℝ)+1))) ≤ _
  exact_mod_cast a

/-! The clock of the bounded scan is already affordable on the smallest tariff. -/
section

theorem Trip.fuel_nat : Guard.fuel y.focus ≤ y.u^12*y.N := by
  have f : 2*y.x.1.pairs+1 ≤ y.N := by have := y.scope.count;omega
  have t : y.x.1.rows + 1 + 1 ≤ y.u^12 := by have := y.scope.space;omega
  have b := Nat.mul_le_mul t f
  change (y.x.1.rows+1)*(2*y.x.1.pairs+1)+1 ≤ _
  rw [add_mul,one_mul] at b
  omega

include p
theorem Trip.floor_bill :
    (y.u:ℝ)^12*y.N ≤ Guard.basic δ y.u y.N (y.u^15) := by
  have b := le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) y.N)
    (one_le_pow₀ (n:=2) (Nat.one_le_cast (α:=ℝ) |>.mpr (logFactor_pos y.N)))
  have c := b.trans (Period.Stock.Meter.rate_basic y.positive p.le)
  unfold Guard.basic
  rw [← Nat.cast_pow]
  exact mul_le_mul (Nat.cast_le.mpr (Nat.pow_le_pow_right y.positive (by decide))) c
    (by positivity) (by positivity)

theorem Trip.fuel_real :
    (Guard.fuel y.focus:ℝ) ≤ Guard.basic δ y.u y.N (y.u^15) :=
  (show (Guard.fuel y.focus:ℝ) ≤ (y.u:ℝ)^12*y.N from by
    exact_mod_cast y.fuel_nat).trans (y.floor_bill p)

end

end NR53.Branched.Rescan.Outer
