import NR53.MerlinAdvance
import NR53.KingletCredits
import NR53.NightingalePublish
import NR53.Guard
import NR53.InitLabTravels
import NR53.InitLabTravelProgram
import NR53.GodwitReport
import NR53.ViewEvents
import NR53.RelayEngine

/-! The test reads the remaining time on the newly produced brief. Fuel is the input duration and is only an upper bound on the number of iterations. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys.Uncut.Timeline.Track.Incremental
open Finset Front Front.Look Front.Look.ScanEnv Front.Look.ScanEnv.Initial
open Front.Archive.Wide Alarm Skew Skew.Hubs Wedge Phys.Bands
open Reserve Reserve.Strand OrderTree Front.Pulse.Journal
variable {F X Y Z : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {a : Track F} {j n m i k s l t d K C N : ℕ} {J : Issuer F}
  {g : Device F} {π : Alarm.Relay.Scan F} {R : Mem Alarm.Relay.State} {δ : ℝ}
  {p : StartCode F} {b : Forward F} {c : BoardCode F}
  {x old : Cabinet F} {U H : Type} [Fintype U] {D : Family F (Fin n) U}
  {L : Hubs D H} {P : H → FamilyOut F (Fin n)} {w : Look L x P}
  {ρ : Fin n → ℕ} {S : Finset ℕ} {base : Mem ℕ} {v : Continuation F}
  {e : Ids} {u : Reserve.Strand.Shears F} {q : Initial.Ledger F}
  {r : Mem F} {h : Mem (Pile F)} {A : PriceIndex}
variable {z : Process F} {o : Recorder F} {f : Rates.Program F} {i₀ : Visit z j}
variable {π₀ : Projector F} {d₀ : Detailed F} {u₀ : ActOut F} {τ : Fin z.a.wide → ℕ}
variable {y₀ : Child i₀} {d₁ : Reserve.Shelf}
variable {g₀ : Refill F} {u₁ : Update F} {C₀ K₀ : ℕ}
variable {a₀ : Advance F} {m₀ : Move F} {p₀ : Publish F} {c₀ : ℕ}

def continuing (F : Type) [Field F] [DecidableEq F] : Code F (After F) Bool :=
  .seq (.pair (.num 0) (.seq .snd (.seq .fst (.seq .snd .snd)))) .lt

def drive (a : Advance F) (m : Move F) (p : Publish F) :
    Code F (Position F × ℕ) (OutputPort F) :=
  .seq (.pair (.seq .fst a) .snd)
    (.seq (NR53.Guard.code (continuing F) (m.seq a)) p)

def travel (a : Advance F) (m : Move F) (p : Publish F) : Code F (Position F) (OutputPort F) :=
  .seq (.pair .id (.seq .snd (.seq .fst (.seq .snd (.seq .fst (.seq .snd .snd)))))) (drive a m p)

theorem travel_run (i : Visit z 0) (a : Advance F) (m : Move F) (p : Publish F) :
    (travel a m p).run i.position = (drive a m p).run (i.position,leftTime z.a.start) := by
  have l : leftTime i.x = leftTime z.a.start := by rw [i.stamp]; rfl
  change (((drive a m p).run (i.position,leftTime i.x)).1,
    0+((drive a m p).run (i.position,leftTime i.x)).2) = _
  rw [l,zero_add]

theorem continuing_run (i : Visit z j) (o : Recorder F) (h : Timeline.Full J z.a) :
    (continuing F).run (i.after o) = (decide (j+1 < z.a.stops),2) := by
  change (decide (0 < leftTime (hopBack i.x)),2) = _
  rw [i.next_stamp]
  by_cases g : j+1 < z.a.stops
  · have e : 0 < leftTime (z.a.states (j+1)) := Track.positive_steps h.script _ g
    rw [decide_eq_true g,decide_eq_true e]
  have e : j+1 = z.a.stops := le_antisymm i.lt (le_of_not_gt g)
  rw [decide_eq_false g,e,show leftTime (z.a.states z.a.stops) = 0 from h.finished]
  rfl

/-! Exact run equations. The terminating branch has no extra update, and earlier branches pay for all tests, calls, and returns. -/
theorem drive_stop (i : Visit z j) (k : ℕ) (m : Move F) (p : Publish F)
    (l : (a₀.run i.position).1 = i.after o)
    (h : Timeline.Full J z.a) (e : j+1 = z.a.stops) :
    (drive a₀ m p).run (i.position,k+1) =
      ((p.run (i.after o)).1,(a₀.run i.position).2 + 7 + (p.run (i.after o)).2) := by
  have t := continuing_run i o h
  rw [decide_eq_false (not_lt.mpr e.ge)] at t
  have g := NR53.Guard.stop (continuing F) (m.seq a₀) (i.after o) k (congrArg Prod.fst t)
  simp only [drive,Code.run,l,g,t,zero_add,add_zero,add_assoc]
  congr 1
  omega

theorem drive_go (i : Visit z j) (k : ℕ) (m : Move F) (p : Publish F)
    (l : (a₀.run i.position).1 = i.after o)
    (h : Timeline.Full J z.a) (e : j+1 < z.a.stops)
    (v : Visit z (j+1)) (a : (m.run (i.after o)).1 = v.position) :
    (drive a₀ m p).run (i.position,k+1) =
      let r := (drive a₀ m p).run (v.position,k)
      (r.1,(a₀.run i.position).2 + 9 + (m.run (i.after o)).2 + r.2) := by
  have t := continuing_run i o h
  rw [decide_eq_true e] at t
  have g := NR53.Guard.go (continuing F) (m.seq a₀) (i.after o) k (congrArg Prod.fst t)
  simp only [drive,Code.run,l,g,t,a,zero_add,add_zero]
  congr 1
  omega

/-! Only scalar credits are used in the proof. No component of the execution reads a suffix sum or the number of stops. -/
def tailSum (n : ℕ) (g : ℕ → ℕ) (j : ℕ) := ∑ i ∈ range (n-j), g (j+i)

theorem tail_step (g : ℕ → ℕ) (d : j < n) :
    tailSum n g j = g j + tailSum n g (j+1) := by
  unfold tailSum
  rw [show n-j = n-(j+1)+1 by omega,sum_range_succ']
  rw [Nat.add_comm (g j) (∑ i ∈ range (n-(j+1)), g (j+1+i))]
  congr 1
  apply sum_congr rfl
  intro i _
  exact congrArg g (by omega)

theorem tail_zero (n : ℕ) (g : ℕ → ℕ) :
    tailSum n g 0 = ∑ j ∈ range n, g j := by simp [tailSum]

def Visit.pending (i : Visit z j) :=
  i.credits + 4*((z.a.wide+1)+tailSum z.a.stops z.budgetAt j)

def Visit.balance (i : Visit z j) (p : Detailed F) (o : Recorder F) (A : ℕ) :=
  i.funds p o + A*logFactor z.a.wide*i.pending

def Process.expenses (z : Process F) (b : Forward F) (c : BoardCode F) (j : ℕ) :=
  tailSum z.a.stops (z.rankCost b c) j

theorem Visit.expenses_step (i : Visit z j) (b : Forward F) (c : BoardCode F) :
    z.expenses b c j = z.rankCost b c j + z.expenses b c (j+1) :=
  tail_step _ i.lt

theorem Visit.pending_step (i : Visit z j) (v : Visit z (j+1)) (o : Recorder F)
    (a : i.frontUnits o + t + v.credits ≤ i.credits + 4*z.budgetAt j) :
    i.frontUnits o + t + v.pending ≤ i.pending := by
  unfold Visit.pending
  rw [tail_step _ i.lt]
  omega

theorem Visit.pending_last (i : Visit z j) (o : Recorder F) :
    i.frontUnits o + (z.a.wide+1) ≤ i.pending := by
  have t := i.last_credit o
  unfold Visit.pending
  rw [tail_step _ i.lt]
  omega

theorem Visit.open_balance (i : Visit z 0) (p : Detailed F) (o : Recorder F) (A : ℕ) :
    i.balance p o A ≤ (1+4*A) * allowance p o i := by
  let n := i.footprint + i.unread + i.w.pulseBase*z.a.top +
    archiveReserve i.w z.unit + (z.a.wide+1) + ∑ j ∈ range z.a.stops, z.budgetAt j
  have l : i.pending ≤ 4*n := by
    unfold Visit.pending Visit.credits Visit.baseCells Visit.pulses
    rw [tail_zero]
    unfold n
    omega
  have t := Nat.mul_le_mul_left (A*logFactor z.a.wide) l
  rw [show A*logFactor z.a.wide*(4*n) = 4*A*(logFactor z.a.wide*n) by ring] at t
  change i.funds p o + _ ≤ (1+4*A)*(i.funds p o + logFactor z.a.wide*n)
  rw [Nat.add_mul 1,Nat.one_mul,Nat.mul_add (4*A)]
  omega

/-! The same inequality absorbs a loop iteration and the last publication. The unscaled record estimate remains independent of the cost of the matrix routines. -/
theorem amortize {q a e e' L u t n n' A B : ℕ} (h : 1 ≤ u) (l : 1 ≤ L)
    (x : 25 ≤ B) (y : A ≤ B)
    (b : q+a+e' ≤ e + A*L*t) (g : u+t+n' ≤ n) :
    q+a+9+16*L*u + (e' + B*L*n') ≤ e + B*L*n := by
  have c := Nat.mul_le_mul_left (B*L) g
  rw [Nat.mul_add,Nat.mul_add] at c
  have f := Nat.mul_le_mul_right t (Nat.mul_le_mul_right L y)
  have d := Nat.mul_le_mul_right u (Nat.mul_le_mul_right L x)
  have k : 9+16*L*u ≤ 25*L*u := by
    have r : 1 ≤ L*u := Nat.mul_pos l h
    rw [Nat.mul_assoc,Nat.mul_assoc 25]
    omega
  omega

theorem accounted {x q a h a' r k m n A : ℕ}
    (e : x ≤ A*(r+q+h)) (s : q+a+9+h+n ≤ m)
    (t : a' ≤ (A+1)*(k+n)) :
    x+9+a+a' ≤ (A+1)*(r+k+m) := by
  have j := Nat.mul_le_mul_left (A+1) s
  simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul] at j e t ⊢
  omega

def multiplier (o : Recorder F) (K C : ℕ) := 25 + K + (3*o.C+1+C)

theorem recorder_le (o : Recorder F) (C n : ℕ) :
    o.rate n + C ≤ (3*o.C+1+C)*logFactor n := by
  rw [Nat.add_mul _ C]
  exact Nat.add_le_add (o.rate_le le_rfl) (Nat.le_mul_of_pos_right _ (logFactor_pos _))

/-! The guard and the two measured query reads are included on every branch. -/
theorem Visit.spend (i : Visit z j) (v : Visit z (j+1)) (p : Detailed F) (o : Recorder F)
    (C : ℕ) (a : i.queryTime o + k + v.funds p o ≤ i.funds p o + K*logFactor z.a.wide*t)
    (u : i.frontUnits o + t + v.credits ≤ i.credits + 4*z.budgetAt j) :
    i.queryTime o + k + 9 + 16*logFactor z.a.wide*i.frontUnits o +
        v.balance p o (multiplier o K C) ≤ i.balance p o (multiplier o K C) :=
  amortize (Nat.succ_pos _) (logFactor_pos _) (by unfold multiplier; omega)
    (by unfold multiplier; omega) a (i.pending_step v o u)

theorem Visit.close (i : Visit z j) (p : Detailed F) (o : Recorder F) (K : ℕ)
    (a : i.queryTime o + k + t ≤ i.bank o + (o.rate z.a.wide+C)*(z.a.wide+1)) :
    i.queryTime o + k + 9 + 16*logFactor z.a.wide*i.frontUnits o + t ≤
      i.balance p o (multiplier o K C) := by
  have g := a.trans (Nat.add_le_add (Nat.le_add_left (i.bank o) (i.reserve p))
    (Nat.mul_le_mul_right _ (recorder_le o C z.a.wide)))
  have u := amortize (n:=i.pending) (n':=0) (B:=multiplier o K C)
    (u:=i.frontUnits o) (Nat.succ_pos _) (logFactor_pos _) (by unfold multiplier;omega)
    (by unfold multiplier;omega) g (by simpa only [Nat.add_zero] using i.pending_last o)
  rw [Nat.mul_zero,Nat.add_zero] at u
  exact u

/-! Termination at the final stop and the separate bound on record size, independent of all costs of the matrix updater. -/
def Settled (b : Forward F) (c : BoardCode F) (p : Detailed F) (o : Recorder F)
    (A W : ℕ) (i : Visit z j) (e : OutputPort F × ℕ) : Prop :=
  ∃ d, e.1 = publication z.a d ∧ Accurate z.a d ∧
    recordCost d.1 z.a.stops ≤ i.balance p o W ∧
    e.2 ≤ (A+1)*(z.expenses b c j + i.balance p o W)

theorem Advances.upper (s : Advances b c o a₀ C) (h : Valid z b c)
    (i : Visit z j) :
    (a₀.run i.position).2 ≤ C * (z.rankCost b c j + i.queryTime o +
      16*logFactor z.a.wide * i.frontUnits o) :=
  (s i h).2.trans (Nat.mul_le_mul_left _ (i.measure o b c))

theorem last_cost {x q a h r k m n A : ℕ}
    (e : x ≤ A*(r+q+h)) (s : q+a+9+h+n ≤ m) :
    n ≤ m ∧ x+7+a ≤ (A+1)*(r+k+m) := by
  have v := accounted (k:=k) (a':=0) e s (Nat.zero_le _)
  omega

theorem final_stop (s : Advances b c o a₀ C₀) (w : Publishes o p₀ c₀)
    (h : Valid z b c) (v : Timeline.Full J z.a) (i : Visit z j)
    (e : j+1 = z.a.stops) (k K : ℕ) (m : Move F) (p : Detailed F) :
    Settled b c p o C₀ (multiplier o K c₀) i
      ((drive a₀ m p₀).run (i.position,k+1)) := by
  obtain ⟨d,r,t,u⟩ := w i h v e z.unit
  rw [drive_stop i k m p₀ (s i h).1 v e]
  refine ⟨d,r,t,?_⟩
  dsimp only
  rw [i.expenses_step b c]
  exact last_cost (s.upper h i) (i.close p o K u)

/-! Induction on the fuel of the actual bounded loop. Record volume is estimated independently of matrix cost throughout. -/
set_option maxHeartbeats 1400000 in
theorem settle (s : Advances b c o a₀ C₀) (w : Publishes o p₀ c₀)
    (m : Moves o d₀ m₀ K) (h : Valid z b c) (v : Timeline.Full J z.a)
    (k : ℕ) (i : Visit z j) (t : z.a.stops ≤ j+k) :
    Settled b c d₀ o C₀ (multiplier o K c₀) i
      ((drive a₀ m₀ p₀).run (i.position,k)) := by
  induction k generalizing j with
  | zero => have := i.lt; omega
  | succ k ih =>
    by_cases e : j+1 < z.a.stops
    · obtain ⟨u,r,q,y,l⟩ := m i h e
      obtain ⟨d,a,g,x,p⟩ := ih u (by omega)
      rw [drive_go i k m₀ p₀ (s i h).1 v e u q]
      have f := i.spend u d₀ o c₀ y l
      refine ⟨d,a,g,x.trans ((Nat.le_add_left _ _).trans f),?_⟩
      dsimp only
      rw [i.expenses_step b c]
      exact accounted (s.upper h i) f p
    exact final_stop s w h v i (le_antisymm i.lt (le_of_not_gt e)) k K m₀ d₀

/-! For every measured pair of board programs there is one bounded control loop. Both the running time and the record it returns are estimated on this unique run. -/
theorem open_limit {x b a s r : ℕ} (A W : ℕ)
    (h : b ≤ (1+4*W)*a) (t : s ≤ b) (p : r ≤ (A+1)*(x+b)) :
    s ≤ (A+1)*(1+4*W)*a ∧ r ≤ (A+1)*(1+4*W)*(x+a) := by
  rw [mul_assoc,mul_assoc (A+1) (1+4*W) (x+a)]
  have e := Nat.le_mul_of_pos_left x (show 0 < 1+4*W by omega)
  refine ⟨t.trans (h.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))),
    p.trans (Nat.mul_le_mul_left _ ?_)⟩
  rw [mul_add]
  exact Nat.add_le_add e h

set_option maxHeartbeats 900000 in
theorem travels (p : Detailed F) (o : Recorder F) (f : Rates.Program F) (l : Projector F)
    (b : Forward F) (c : BoardCode F) : ∃ y L, Travels b c p o y L := by
  obtain ⟨a,A,e⟩ := advance_program b c o
  obtain ⟨m,K,r⟩ := move_program o p f l
  obtain ⟨d,C,g⟩ := publish_program o
  refine ⟨travel a m d,(A+1)*(1+4*multiplier o K C),?_⟩
  intro z J i h v
  have n : z.a.stops ≤ 0 + leftTime z.a.start := by simpa using v.duration
  obtain ⟨q,y,w,t,u⟩ := settle e g r h v _ i n
  rw [travel_run i a m d]
  refine ⟨q,y,w,?_⟩
  unfold Process.expenses at u
  rw [tail_zero,rank_cost] at u
  exact open_limit A _ (i.open_balance p o _) t u

/-! Combine the start, internal loop and terminal code. The board and relay witnesses are provided by their constructors, for all dimensions at once. -/
theorem executable (J : Issuer F) (g : 0 < δ) (l : Projector F) :
    ∃ (q : Code F (Width.Input F) (OutputPort F)) (C : ℕ),
      ∀ {a : Track F} {s : Front.Archive.Wide.Seed F} {N : ℕ},
      Selected J a → a.Sparse (16*a.high) → a.cols ≤ N → Cruise.initialMass a ≤ 10*N →
      Primitive s a.wide (thin a.start).2 → Front.Archive.Wide.capacity s ≤ 10000*N*a.high →
      let t := q.run (a.launch,s)
      ∃ d, t.1 = publication a d ∧ Accurate a d ∧
        recordCost d.1 a.stops ≤ C*startWork a N ∧
        (t.2:ℝ) ≤ C*(a.coreCost δ a.depthLimit + startWork a N) := by
  obtain ⟨p⟩ := detailed_exists F
  obtain ⟨r⟩ := Rates.program_exists F
  obtain ⟨o⟩ := recorder_exists F
  obtain ⟨γ⟩ := Look.device F
  obtain ⟨π,k,e⟩ := Alarm.Relay.engine F
  exact travel_program F J γ e g p o r (travels p o r l)

end NR53.Phys.Uncut.Timeline.Track.Incremental
