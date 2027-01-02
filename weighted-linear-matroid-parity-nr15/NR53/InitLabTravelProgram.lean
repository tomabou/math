import NR53.InitLabBudgetAt
import NR53.InitLabVisitSource
import NR53.InitLabBudgetStep
import NR53.InitLabTravels
import NR53.InitLabTravelBatch

/-! Before the terminal stop, the registration count is exactly the table of fresh axes. The terminal stop is charged once using the full row by column rectangle. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys.Uncut.Timeline.Track.Incremental
open Finset Front Front.Look Front.Look.ScanEnv Front.Look.ScanEnv.Initial
open Skew Skew.Hubs Wedge Reserve Reserve.Strand Front.Archive.Wide
variable {F X : Type} [Field F] [DecidableEq F]
  {a : Track F} {I : Type*} {T : I → ℝ} {n k i j N : ℕ}
  {s : Front.Archive.Wide.Seed F} {x : Cabinet F}
  {U H : Type} [Fintype U] {D : Family F (Fin a.wide) U}
  {R : Hubs D H} {P : H → FamilyOut F (Fin a.wide)}
  {w : Look R a.start P} {A : PriceIndex} {v : Continuation F}

section
variable {u : Track.StartCode F} {J : Issuer F} {π : Alarm.Relay.Scan F}
    {γ : Device F} {hist : Mem Alarm.Relay.State} {δ : ℝ} {K C t : ℕ}
    {b : Forward F} {c : BoardCode F}
    {p : Scanner F} {o : Initial.Recorder F} {r : Rates.Program F}
open Front.Pulse.Journal

theorem pair_registers (h : a.Sound) (l : j+k < a.stops) :
    (∑ i ∈ range k, ratePairs a.wide (a.states (j+i))) =
      bankPairs a.wide (a.states j) k := by
  induction k generalizing j with
  | zero => simp [bankPairs,freshTotal]
  | succ k ih =>
    have y : 0 < leftTime (a.states j) := positive_steps h.script j (by omega)
    have u : 0 < leftTime (hopBack (a.states j)) := by
      rw [← state_next]
      exact positive_steps h.script _ (by omega)
    rw [sum_range_succ',add_comm,bankPairs_step y u]
    simp only [Nat.add_zero,← Nat.add_assoc,show ∀ i, j+i+1 = j+1+i by intros;omega]
    rw [ih (j:=j+1) (by omega),state_next]

theorem pair_rectangle (x : Cabinet F) (h : x.1.1.1.1.1.2 ≤ n) :
    ratePairs n x ≤ 2*(x.1.1.1.1.1.2+1)*(n+1) := by
  classical
  let t := x.1.1.1.1.1.2
  have b : (freshSet (small n t) x).card ≤ t+1 :=
    (card_filter_le ..).trans ((small_card h).le.trans (Nat.le_succ _))
  have e : (freshSet (univ : Finset (Fin n)) x).card ≤ n+1 :=
    (card_le_univ _).trans ((Fintype.card_fin _).le.trans (Nat.le_succ _))
  exact (Nat.add_le_add (Nat.mul_le_mul_right (n+1) b)
    (Nat.mul_le_mul_right (t+1) e)).trans_eq (by unfold t; ring)

theorem pair_total (h : a.Sound) :
    (∑ j ∈ range a.stops, ratePairs a.wide (a.states j)) ≤
      40*(a.top+1)*(a.wide+1) := by
  obtain ⟨U,H,u,D,R,P,g⟩ := h.base
  by_cases y : a.stops = 0
  · simp [y]
  obtain ⟨k,l⟩ := Nat.exists_eq_succ_of_ne_zero y
  have d := pair_registers (j:=0) (k:=k) h (by omega)
  simp only [zero_add] at d
  have p : bankPairs a.wide (a.states 0) k ≤ 38*(a.top+1)*(a.wide+1) :=
    g.quota h.order _
  have f := pair_rectangle (n:=a.wide) (a.states k) ((h.top_at k).le.trans g.root.data.bound)
  rw [h.top_at] at f
  rw [l,sum_range_succ,d]
  exact (Nat.add_le_add p f).trans_eq (by unfold top;ring)

/-! Use the event and pair bounds with the actual unit price at this width. The extra terminal allowance is absorbed by twice the charge for interior registrations. -/
def eventFactor : ℕ := 4*(311320000*40000000)

theorem double_registers {q b n e l β S : ℕ} (g : q ≤ 40*(b+1)*(n+1)) :
    2*(43000*(e+q+l)*(β+1)^2*S) ≤
      4*(43000*(e+38*(b+1)*(n+1)+l)*(β+1)^2*S) := by
  have v : e+q+l ≤ 2*(e+38*(b+1)*(n+1)+l) := by
    rw [Nat.mul_assoc 40] at g
    rw [Nat.mul_assoc 38]
    omega
  exact (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right S (Nat.mul_le_mul_right ((β+1)^2)
    (Nat.mul_le_mul_left 43000 v)))).trans_eq (by ring)

theorem budget_events (h : a.Sound) (f : Alarm.Relay.Performs π k)
    (c : a.cols ≤ N) (g : Cruise.initialMass a ≤ 10*N)
    (e : (∑ j ∈ range a.stops, ((firstProcess a s π γ hist).record j).1) ≤
      1728*(a.high*a.cols)) :
    (∑ j ∈ range a.stops, (firstProcess a s π γ hist).budgetAt j) ≤
      eventFactor * totalWork a.high N a.window := by
  have m := Width.within h c g
  have q := e.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ c))
  have v := m.product (m.event_volume (counted_stops h f c g) q)
  refine (budget_sum _).trans ((double_registers (pair_total h)).trans ?_)
  rw [eventFactor,Nat.mul_assoc 4]
  exact Nat.mul_le_mul_left 4 v

/-! The starting disruption potential and transcript credit cover every exceptional row scan and the full event ledger. The remaining work is the sum of the measured per-stop allowances. -/
def budgetFactor : ℕ := 3360000829 + eventFactor

theorem budget_begin {W : Look R x P} (u : x = a.start)
    (h : Bounds a.start a.wide (startLimit a) (10*Width.width a) a.high N a.window) :
    W.pulseBase*a.top + Initial.archiveReserve W (startUnit a) + (a.wide+1) ≤
      3360000829 * totalWork a.high N a.window := by
  subst x
  have l : W.pulseBase ≤ 28*N := by
    have r := W.pulseBase_le
    have t := h.stack.trans h.count
    have b := h.wide
    omega
  have y : a.wide+1 ≤ totalWork a.high N a.window :=
    h.axes.trans (h.tall.trans ((base_volume ..).trans h.volume_le))
  have q : W.pulseBase*a.top ≤ 28*totalWork a.high N a.window := h.missed l
  have j : Initial.archiveReserve W (startUnit a) ≤ 3360000800*totalWork a.high N a.window :=
    h.archive W
  omega

theorem budget_bound (i : Visit (firstProcess a s π γ hist) 0)
    (h : a.Sound) (f : Alarm.Relay.Performs π k) (c : a.cols ≤ N)
    (g : Cruise.initialMass a ≤ 10*N)
    (e : (∑ j ∈ range a.stops, ((firstProcess a s π γ hist).record j).1) ≤
      1728*(a.high*a.cols)) :
    i.w.pulseBase*a.top + Initial.archiveReserve i.w (startUnit a) + (a.wide+1) +
      (∑ j ∈ range a.stops, (firstProcess a s π γ hist).budgetAt j) ≤
        budgetFactor * totalWork a.high N a.window := by
  rw [budgetFactor,Nat.add_mul]
  exact Nat.add_le_add
    (budget_begin (W:=i.w) (a:=a) i.stamp (Width.within h c g))
    (budget_events h f c g e)

end

/-! The two opening lists have total length at most twice the width. The untouched compressed buckets are bounded by the area of the seed before any logarithmic factor is applied. -/
section
open Phys.Bands Front.Pulse.Journal
variable {u : Track.StartCode F} {J : Issuer F} {π : Alarm.Relay.Scan F}
    {γ : Device F} {hist : Mem Alarm.Relay.State} {δ : ℝ} {K C t : ℕ}
    {b : Forward F} {c : BoardCode F} {z : Process F}
    {p : Detailed F} {o : Initial.Recorder F} {r : Rates.Program F}

def travelFactor (C : ℕ) : ℕ := C + (30002 + budgetFactor)

theorem before_stock {W : Look R x P} (u : x = a.start)
    (d : Primitive s a.wide (thin a.start).2) (l : Archive.Wide.capacity s ≤ 10000*N*a.high)
    (h : Bounds a.start a.wide (startLimit a) (10*Width.width a) a.high N a.window) :
    unopened W a.start (preparedKeys s a.start) ≤ 30000*totalWork a.high N a.window := by
  subst x
  have g := (base_volume ..).trans h.volume_le
  apply le_trans (unopened_init W _)
  apply le_trans (ready_mass d (thin a.start) _)
  exact (Nat.mul_le_mul_left 3 l).trans
    ((show 3*(10000*N*a.high) = 30000*(a.high*N) by ring).le.trans (Nat.mul_le_mul_left _ g))

theorem first_footprint (i : Visit z 0) (e : i.e.1 = z.a.wide) :
    i.footprint ≤ 2*z.a.wide := by
  have l : i.w.injected.card ≤ z.a.wide := (card_le_univ _).trans_eq (Fintype.card_fin _)
  rw [Visit.footprint,e,i.coefficients.2.length]
  omega

theorem opening_stock (i : Visit (firstProcess a s π γ hist) 0)
    (e : i.e.1 = a.wide) (d : Primitive s a.wide (thin a.start).2)
    (l : Archive.Wide.capacity s ≤ 10000*N*a.high)
    (h : Bounds a.start a.wide (startLimit a) (10*Width.width a) a.high N a.window) :
    i.footprint + i.unread ≤ 30002*totalWork a.high N a.window := by
  have g := h.wide.trans (h.tall.trans ((base_volume ..).trans h.volume_le))
  have u := (first_footprint i e).trans (Nat.mul_le_mul_left _ g)
  have v : i.unread ≤ 30000*totalWork a.high N a.window :=
    before_stock (W:=i.w) (a:=a) i.stamp d l h
  exact (Nat.add_le_add u v).trans_eq (by ring)

/-! Multiply the stock and event charges by the common inspection rate. Startup allocations have already paid their own scalar overhead. -/
theorem opening_fees {t₀ t₁ t₂ t₃ t₄ t₅ t₆ ℓ L W : ℕ}
    (h : t₀+t₁ ≤ C*(W*L)) (m : ℓ ≤ L)
    (u : t₂+t₃ ≤ 30002*W) (e : t₄+t₅+t₆+t ≤ budgetFactor*W) :
    t₀+t₁ + ℓ*(t₂+t₃+t₄+t₅+t₆+t) ≤ travelFactor C*(W*L) := by
  rw [travelFactor,Nat.add_mul]
  apply Nat.add_le_add h
  rw [show t₂+t₃+t₄+t₅+t₆+t = t₂+t₃+(t₄+t₅+t₆+t) by ring]
  exact (Nat.mul_le_mul m (Nat.add_le_add u e)).trans_eq (by ring)

theorem allowance_bound (p : Detailed F) (o : Initial.Recorder F)
    (i : Visit (firstProcess a s π γ hist) 0) (h : a.Sound)
    (f : Alarm.Relay.Performs π k) (c : a.cols ≤ N) (g : Cruise.initialMass a ≤ 10*N)
    (d : Primitive s a.wide (thin a.start).2) (l : Archive.Wide.capacity s ≤ 10000*N*a.high)
    (e : (∑ j ∈ range a.stops, ((firstProcess a s π γ hist).record j).1) ≤
      1728*(a.high*a.cols))
    (y : i.e.1 = a.wide)
    (r : i.reserve p + o.fund i.w (startUnit a) 0 i.q ≤ C*startWork a N) :
    allowance p o i ≤ travelFactor C*startWork a N := by
  have m := Width.within h c g
  exact opening_fees r m.logarithm (opening_stock i y d l m) (budget_bound i h f c g e)

end

/-! The initial unopened buckets are charged to the compressed directory. The additional pass computing the depth has linear cost in the width. -/
section
variable {u : Track.StartCode F} {J : Issuer F} {π : Alarm.Relay.Scan F}
    {γ : Device F} {hist : Mem Alarm.Relay.State} {δ : ℝ} {K C t : ℕ}
    {b : Forward F} {c : BoardCode F}
    {p : Scanner F} {o : Initial.Recorder F} {r : Rates.Program F}

theorem before_unread (w : Look R a.start P) (d : Primitive s a.wide (thin a.start).2)
    (l : Archive.Wide.capacity s ≤ 10000*N*a.high)
    (h : Bounds a.start a.wide (startLimit a) (10*Width.width a) a.high N a.window) :
    unopened w a.start (preparedKeys s a.start) ≤ 30000*startWork a N := by
  have g : a.high*N ≤ startWork a N :=
    (base_volume ..).trans (h.volume_le.trans (Nat.le_mul_of_pos_right _ (logFactor_pos _)))
  apply le_trans (unopened_init w _)
  apply le_trans (ready_mass d (thin a.start) _)
  exact (Nat.mul_le_mul_left 3 l).trans
    ((show 3*(10000*N*a.high) = 30000*(a.high*N) by ring).le.trans (Nat.mul_le_mul_left _ g))

theorem first_charge {t D q e f v l y z w : ℕ}
    (h : t + q + f + e + v ≤ C*w)
    (b : l ≤ D*w) (r : y ≤ 30000*w) (p : 1 ≤ w) :
    l+z+t+1 + q + f + (e+v) + y ≤ z + (D+C+30001)*w := by
  rw [Nat.add_mul,Nat.add_mul]
  omega

theorem width_start (h : Bounds a.start a.wide (startLimit a) (10*Width.width a)
    a.high N a.window) : a.wide+1 ≤ startWork a N :=
  h.axes.trans (h.tall.trans ((base_volume ..).trans
    (h.volume_le.trans (Nat.le_mul_of_pos_right _ (logFactor_pos _)))))

/-! Wire the board and relay initialization to the rest of the measured batch. The only additional literal is the initial stop counter. -/
def firstPosition (x : Launch F) (z : StartResult F) (t : StartOut F) : Position F :=
  ((((x,z.1),t.1),0),t.2.1,z.2.1,z.2.2,t.2.2)

def placeFirst (F : Type) [Field F] [DecidableEq F] :
    Code F ((Launch F × StartResult F) × StartOut F) (Position F) :=
  let x : Code F ((Launch F × StartResult F) × StartOut F) _ := .seq .fst .fst
  let z : Code F ((Launch F × StartResult F) × StartOut F) _ := .seq .fst .snd
  let t : Code F ((Launch F × StartResult F) × StartOut F) _ := .snd
  let l := ((x.pair (z.seq .fst)).pair (t.seq .fst)).pair (.num 0)
  .pair l (.pair (t.seq (.seq .snd .fst)) (.pair (z.seq (.seq .snd .fst))
    (.pair (z.seq (.seq .snd .snd)) (t.seq (.seq .snd .snd)))))

theorem placeFirst_run (x : Launch F) (z : StartResult F) (t : StartOut F) :
    (placeFirst F).run ((x,z),t) = (firstPosition x z t,1) := rfl

def initialPosition (d : DepthCode F) (u : Track.StartCode F)
    (y : Code F (Width.Input F) (StartOut F)) : Code F (Width.Input F) (Position F) :=
  .seq (.pair (.pair .fst (.seq .fst (.seq d u))) y) (placeFirst F)

theorem initialPosition_run (d : DepthCode F) (u : Track.StartCode F)
    (y : Code F (Width.Input F) (StartOut F)) (x : Launch F) (s : Front.Archive.Wide.Seed F) :
    let a := d.run x
    let b := u.run a.1
    let t := y.run (x,s)
    (initialPosition d u y).run (x,s) = (firstPosition x b.1 t.1,a.2+b.2+t.2+1) := by
  simp only [initialPosition,Code.run,placeFirst_run,zero_add]

/-! All witnesses for the first visit come from the same controller run. The measured charge retains the exact time of the numerical core so it can be combined with that core's later costs. -/
set_option maxHeartbeats 1500000 in
theorem Started.arrival {y : StartOut F} {D₁ l : ℕ}
    (h : Full J a) (f : Alarm.Relay.Performs π k)
    (d : Primitive s a.wide (thin a.start).2)
    (Q : Archive.Wide.capacity s ≤ 10000*N*a.high)
    (m : Bounds a.start a.wide (startLimit a) (10*Width.width a) a.high N a.window)
    (x : Started p o w s y t (C*startWork a N))
    (r : l ≤ D₁*(a.wide+1)) (hist : Mem Alarm.Relay.State) (γ : Device F) (z : ℕ) :
    let a₀ := firstProcess a s π γ hist
    ∃ i : Visit a₀ 0,
      firstPosition a.launch (a.staticMaps a.depthLimit,a.beforeBoard 0,hist 0) y = i.position ∧
      l+z+t+1 + p.reserveAt i.w a₀.level a.capacity i.ρ i.S +
        o.fund i.w (startUnit a) 0 i.q + i.footprint + i.unread ≤
          z + (D₁+C+30001)*startWork a N := by
  obtain ⟨v,u,e,q,j,b,S,rfl,g,l₀,c,d₀,k₀,h₀,r₀,Y⟩ := x
  let i : Visit (firstProcess a s π γ hist) 0 :=
    { lt := first_positive h
      x := a.start
      stamp := rfl
      U := U
      H := H
      D := D
      L := R
      P := P
      w := w
      ρ := initialOrder a.start
      S := S
      v := v
      u := u
      e := e
      q := q
      h := j
      r := b
      index := g
      ready := first_aligned w h f
      safe := first_safe h f l₀
      along := first_along w h
      coefficients := c
      edits := d₀
      history := k₀
      fillers := h₀
      row := r₀ }
  refine ⟨i,rfl,?_⟩
  have B := width_start m
  exact first_charge (z:=z) Y (r.trans (Nat.mul_le_mul_left _ B)) (before_unread w d Q m)
    ((Nat.succ_le_succ (Nat.zero_le _)).trans B)

end

/-! Separate the numerical initialization charge from the credit delivered to the control loop. The numerical run appears exactly once across initialization and subsequent stops. -/
section
open Phys.Bands Front.Pulse.Journal
variable {u : Track.StartCode F} {J : Issuer F} {π : Alarm.Relay.Scan F}
    {γ : Device F} {hist : Mem Alarm.Relay.State} {δ : ℝ} {K C t : ℕ}
    {b : Forward F} {c : BoardCode F} {z : Process F}
    {p : Detailed F} {o : Initial.Recorder F} {r : Rates.Program F}

theorem reserve_split {l b q f e h M x : ℕ}
    (g : l+0+b+1 + q + f + e + h ≤ 0+M) :
    l+x+b+1 ≤ x+M ∧ q+f ≤ M := by omega

set_option maxHeartbeats 1600000 in
theorem travel_begin (F : Type) [Field F] [DecidableEq F] (u : Track.StartCode F)
    (p : Detailed F) (o : Initial.Recorder F) (r : Rates.Program F) :
    ∃ (q : Code F (Width.Input F) (Position F)) (C : ℕ),
      ∀ {a : Track F} {s : Front.Archive.Wide.Seed F} {J : Issuer F}
      {π : Alarm.Relay.Scan F} {k : ℕ} {γ : Device F} {hist : Mem Alarm.Relay.State}
      {δ : ℝ} {b : Forward F} {c : BoardCode F} {K N : ℕ},
      Full J a → Alarm.Relay.Performs π k → a.CorePath δ π γ a.depthLimit u b c K hist →
      a.cols ≤ N → Cruise.initialMass a ≤ 10*N →
      Primitive s a.wide (thin a.start).2 → Archive.Wide.capacity s ≤ 10000*N*a.high →
      let z := firstProcess a s π γ hist
      let t := q.run (a.launch,s)
      ∃ i : Visit z 0, Valid z b c ∧ t.1 = i.position ∧
        allowance p o i ≤ C*startWork a N ∧
        t.2 ≤ (u.run (a.startInput a.depthLimit)).2 + C*startWork a N := by
  classical
  obtain ⟨d,A,l⟩ := depth_code F
  obtain ⟨q,C,y⟩ := measured_batch F p.scanner o r
  let B := A+C+30001
  refine ⟨initialPosition d u q,travelFactor B,?_⟩
  intro a s J π k γ hist δ b c K N h f g n m e Q
  obtain ⟨U,H,v,D,R,P,j⟩ := h.base
  let _ : Fintype H := Fintype.ofSurjective R.ofAxis (fun k => ⟨_,R.own k⟩)
  obtain ⟨w⟩ := j.inspect h.entry.positive
  obtain ⟨y₀,y₁⟩ := y w h.toExposed n m e Q
  obtain ⟨i,t,r'⟩ := y₀.arrival h f e Q (Width.within h.toSound n m) (l a).2 hist γ 0
  have a₀ : i.e.1 = a.wide :=
    (congrArg (fun q : Position F => q.2.1.1.1.2.2.1) t).symm.trans y₁
  obtain ⟨r₀,r₁⟩ := reserve_split (x:=(u.run (a.startInput a.depthLimit)).2) r'
  have a₁ : B ≤ travelFactor B := Nat.le_add_right _ _
  simp only [initialPosition_run,(l a).1,g.start]
  exact ⟨i,first_valid h f g e,t,allowance_bound p o i h.toSound f n m e Q g.contacts a₀ r₁,
    r₀.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ a₁) _)⟩

/-! The record-size estimate uses the control allowance alone. Only the measured running time needs the numerical core bound. -/
def outerFactor (B L K : ℕ) := (L+1)*(K+B)

theorem outer_record {q A B L K W : ℕ} (u : q ≤ L*A) (v : A ≤ B*W) :
    q ≤ outerFactor B L K * W := by
  rw [outerFactor,Nat.mul_assoc]
  exact u.trans (Nat.mul_le_mul (Nat.le_succ _) (v.trans
    (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))))

theorem outer_natural {l r x y A B L W : ℕ} (u : l ≤ x+B*W)
    (v : r ≤ L*(y+A)) (g : A ≤ B*W) :
    l+r ≤ (L+1)*((x+y)+B*W) := by
  rw [Nat.succ_mul,Nat.add_comm _ (x+y+B*W)]
  exact Nat.add_le_add (u.trans (Nat.add_le_add_right (Nat.le_add_right _ _) _))
    (v.trans (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.le_add_left _ _) g)))

theorem outer_real {l r x y A B L K W : ℕ} {E : ℝ}
    (h : 0 ≤ E) (u : l ≤ x+B*W)
    (v : r ≤ L*(y+A)) (g : A ≤ B*W) (e : ((x+y:ℕ):ℝ) ≤ K*E) :
    ((l+r:ℕ):ℝ) ≤ outerFactor B L K*(E+W) := by
  have f := Nat.cast_le (α:=ℝ) |>.mpr (outer_natural u v g)
  rw [Nat.cast_mul,Nat.cast_add (x+y),Nat.cast_mul B] at f
  refine f.trans ?_
  rw [outerFactor,Nat.cast_mul,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  refine (add_le_add e (le_refl _)).trans ?_
  rw [Nat.cast_add]
  simp only [mul_add,add_mul]
  linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) B) h,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) K) (Nat.cast_nonneg (α:=ℝ) W)]

theorem core_nonnegative (h : a.Sound) (g : 0 ≤ δ) :
    0 ≤ a.coreCost δ a.depthLimit :=
  add_nonneg (mul_nonneg (zero_le_one.trans (Windows.Pending.one_scale g h.fit.live))
    (by positivity)) (Nat.cast_nonneg _)

/-! One uniform program composes the measured start, the actual numerical path, and the certified loop. Its public inputs are the launch and old compressed seed. Its record-size bound is independent of the numerical cost. -/
set_option maxHeartbeats 1400000 in
theorem travel_program (F : Type) [Field F] [DecidableEq F]
    (J : Issuer F) (γ : Device F) {π : Alarm.Relay.Scan F} {k : ℕ} {δ : ℝ}
    (f : Alarm.Relay.Performs π k) (g : 0 < δ)
    (p : Detailed F) (o : Initial.Recorder F) (r : Rates.Program F)
    (v : ∀ b c, ∃ y L, Travels b c p o y L) :
    ∃ (q : Code F (Width.Input F) (OutputPort F)) (C : ℕ),
      ∀ {a : Track F} {s : Front.Archive.Wide.Seed F} {N : ℕ},
      Selected J a → a.Sparse (16*a.high) → a.cols ≤ N → Cruise.initialMass a ≤ 10*N →
      Primitive s a.wide (thin a.start).2 → Archive.Wide.capacity s ≤ 10000*N*a.high →
      let t := q.run (a.launch,s)
      ∃ d, t.1 = publication a d ∧ Accurate a d ∧
        recordCost d.1 a.stops ≤ C*startWork a N ∧
        (t.2:ℝ) ≤ C*(a.coreCost δ a.depthLimit + startWork a N) := by
  obtain ⟨u,b,c,K,m⟩ := core_programs J γ f g
  obtain ⟨x,B,h⟩ := travel_begin F u p o r
  obtain ⟨y,L,j⟩ := v b c
  refine ⟨x.seq y,outerFactor B L K,?_⟩
  intro a s N h₀ h₁ n z e l
  obtain ⟨hist,w⟩ := m a a.depthLimit h₀ h₁ a.depth_prepared
  obtain ⟨i,k₀,q,t₀,t₁⟩ := h h₀.toFull f w n z e l
  obtain ⟨d,u₀,u₁,u₂,u₃⟩ := j i k₀ h₀.toFull
  simp only [Code.run,q]
  exact ⟨d,u₀,u₁,outer_record u₂ t₀,
    outer_real (core_nonnegative h₀.toSound g.le) t₁ u₃ t₀ w.cost⟩

end

end NR53.Phys.Uncut.Timeline.Track.Incremental
