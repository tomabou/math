import GMP

/-!
# Successful days in the last range

The main time proof allows a successful search its distance in rounds
and a miss n rounds. Here we read the first-hit tag in the same program
and retain the sharper counts from the paper. Each gain of distance λ
uses exactly (λ+1)/2 rounds, including the interrupted round. With d
successes remaining and optimum ν this is at most floor(ν/d). The final
miss costs exactly floor(n/2) rounds, also when there are no successes.
-/

namespace GMP.Days

open GMP.Outer GMP.Search GMP.Search.Ordered GMP.Search.Schedule GMP.Panels UMP

set_option maxRecDepth 3000
set_option maxHeartbeats 500000

/-! First work with the existing execution record alone. The estimate
does not require any assumption on ties between shortest gains. -/

section Log

variable {F : Type} [Field F] {n m : ℕ} {A : PairMatrix F n m}
  {s t u : Selection m} {ts : List (Selection m)}

/-- Round counts for the successes in the driver's terminal log. -/
def visits (s : Selection m) (ts : List (Selection m)) : List ℕ :=
  (Driver.Log.terminal s ts).map fun e => (e.1+1)/2

/-- Keep the target cardinality in the projection estimate instead of
bounding twice that cardinality by the row count. -/
theorem remaining (hs : Independent A s) (step : Shortest A s t)
    (tail : Route A t ts u) :
    (distance s t+1)/2 ≤ u.card/(ts.length+1) := by
  have lo : Lower A s (distance s t) := ⟨hs,step.2⟩
  have h := lo.deficit tail.optimal.1
  have d : u.card-s.card = ts.length+1 := by rw [tail.length,step.1.2]; omega
  rw [d] at h
  rw [Nat.le_div_iff_mul_le (show 0 < ts.length+1 by omega),Nat.mul_comm]
  have cut := Nat.mul_le_mul_left (ts.length+1) (Nat.div_mul_le_self (distance s t+1) 2)
  rw [← Nat.mul_assoc] at cut
  omega

theorem integral (h : Route A s ts u) :
    (visits s ts).sum ≤ ∑ i ∈ Finset.range ts.length, u.card/(i+1) := by
  induction h with
  | halt => simp [visits,Driver.Log.terminal]
  | advance hs step tail ih =>
    simp only [visits,Driver.Log.terminal,List.map_cons,List.sum_cons,List.length_cons,
      Finset.sum_range_succ] at ih ⊢
    rw [Nat.add_comm]
    exact Nat.add_le_add ih (remaining hs step tail)

theorem harmonic (h : Route A s ts u) :
    ((visits s ts).sum : ℝ) ≤ u.card * Time.mass ts.length := by
  refine (Nat.cast_le.mpr (integral h)).trans ?_
  rw [Nat.cast_sum,Time.mass,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [← div_eq_mul_inv]
  simpa only [Nat.cast_add,Nat.cast_one] using
    (Nat.cast_div_le : (↑(u.card/(i+1)) : ℝ) ≤ (u.card : ℝ)/↑(i+1 : ℕ))

/-- The extra miss and the zero-deficit case are included explicitly. -/
theorem full (h : Route A s ts u) :
    ((visits s ts).sum : ℝ) + ((n/2 : ℕ) : ℝ) ≤
      (u.card : ℝ) * Time.mass (u.card-s.card) + ((n/2 : ℕ) : ℝ) := by
  have count : u.card-s.card = ts.length := by rw [h.length]; omega
  rw [count]
  exact add_le_add (harmonic h) le_rfl

/-- Applicable to the witness returned by Capped.Laws.tally. -/
theorem replay {K cap : ℕ → ℕ} {r : Driver.Report m} (h : Driver.Replay A K cap s r) :
    r.singles.length = r.answer.card - r.boundary.card ∧
    r.singles.length ≤ Nat.sqrt n ∧
    ((visits r.boundary r.singles).sum : ℝ) + ((n/2 : ℕ) : ℝ) ≤
      r.answer.card * Time.mass (r.answer.card - r.boundary.card) + ((n/2 : ℕ) : ℝ) := by
  exact ⟨by rw [h.terminal.length]; omega,h.single_count,full h.terminal⟩

end Log

/-! Read the number of rounds from the actual reply to the service.
In particular the last incomplete round is included on a hit. -/

section Tags

variable {n m : ℕ} {G : Instance (Fin n) (Fin m)} {s : Selection m}
    {P : Calls.Service} {C : ℝ}

def count (n : ℕ) (s : Selection m) : Option (Selection m) → ℕ
  | none => n/2
  | some t => (distance s t+1)/2

theorem exact_tag {z : Calls.Reply} (a : Calls.Agrees G s (n/2) z)
    (hs : Independent G.matrix s) :
    elapsed (n/2) z.2.2 = count n s (Search.next G.matrix s) := by
  have tag := a.report.2
  unfold Search.next runUntil
  cases eq : (HI.Reverse.execute G.matrix s (2*m+n) (n/2)).1 with
  | done t =>
    rw [eq] at tag
    have miss : z.2.2.1 = false := tag
    simp [count,elapsed,miss]
  | hit t j x y =>
    rw [eq] at tag
    have hit : z.2.2 = (true,j,Names.num x,Names.num y) := tag
    have d : distance s (HI.Reverse.project s t x y) = 2*j+1 :=
      (HI.Reverse.hit_shape hs (Nat.le_add_right _ _) eq).2
    simp [count,elapsed,hit,d]
    omega

def reached (P : Calls.Service) (G : Instance (Fin n) (Fin m)) (s : Selection m) :=
  elapsed (n/2) (P.run (n/2,board G s)).1.2.2

def bill (P : Calls.Service) (G : Instance (Fin n) (Fin m)) (s : Selection m) :=
  ((Calls.nextCode P).run (board G s)).2

/-- Same output, service and projection as Calls.Solves.terminal, retaining
the actual count instead of applying Agrees.span and search_mono. -/
theorem measured (h : Calls.Solves P G C) (hs : Independent G.matrix s) :
    ((Calls.nextCode P).run (board G s)).1 = response G s (Search.next G.matrix s) ∧
    reached P G s = count n s (Search.next G.matrix s) ∧
    (bill P G s : ℝ) ≤ (C+800)*Time.search n m (reached P G s) := by
  obtain ⟨agree,cost⟩ := h.run _ hs (n/2) (by omega)
  obtain ⟨out,work⟩ := agree.finish hs
  let r := reached P G s
  have cm : (m : ℝ) ≤ Time.search n m r := Calls.m_search h.vertices _
  have cn : (n : ℝ) ≤ 4*m := by exact_mod_cast h.reduced
  have unit := one_search h.vertices h.labels r
  have overhead := Nat.cast_le (α := ℝ) |>.mpr work
  unfold Tree.capacity at overhead
  rw [bill,Calls.next_eq]
  refine ⟨out,exact_tag agree hs,?_⟩
  change (↑((P.run (n/2,board G s)).2 +
    (Calls.finish (P.run (n/2,board G s)).1).2+3) : ℝ) ≤
      (C+800)*Time.search n m r
  change (↑(P.run (n/2,board G s)).2 : ℝ) ≤ C*Time.search n m r at cost
  push_cast at overhead ⊢
  linarith only [overhead,cost,cm,cn,unit]

end Tags

/-! Match the UMP list of successive real selections against the
physical terminal loop. The list s :: ts contains precisely the inputs
of all calls, ending at the unique miss. -/

section Loop

variable {n m f : ℕ} {G : Instance (Fin n) (Fin m)} {s : Selection m}
    {P : Calls.Service} {C : ℝ}

def work (P : Calls.Service) (G : Instance (Fin n) (Fin m)) (s : Selection m)
    (ts : List (Selection m)) := ((s::ts).map (bill P G)).sum

def dates (P : Calls.Service) (G : Instance (Fin n) (Fin m)) (s : Selection m)
    (ts : List (Selection m)) := (s::ts).map (reached P G)

theorem loop (h : Calls.Solves P G C) (hs : Independent G.matrix s)
    (room : n < 2*(s.card+f)) (i : ℕ) :
    let y := drive (Search.next G.matrix) f s
    Cost.untilFrom (fun _ => (Calls.nextCode P).run) f i (board G s) =
      (board G y.2,work P G s y.1 + 3*y.1.length + 2) ∧
    dates P G s y.1 = visits s y.1 ++ [n/2] := by
  induction f generalizing s i with
  | zero =>
    have := hs.bound
    omega
  | succ f ih =>
    obtain ⟨answer,date,_⟩ := measured h hs
    have ok := Search.spec G.matrix s hs
    rw [Cost.untilFrom,answer]
    cases eq : Search.next G.matrix s with
    | none =>
      rw [eq] at date
      simp only [drive,eq,response,ite_true,work,bill,dates,date,count,visits,
        Driver.Log.terminal,List.map_nil,List.map_cons,List.nil_append,List.sum_cons,
        List.sum_nil,List.length_nil,Nat.add_zero,Nat.mul_zero,true_and]
    | some t =>
      rw [eq] at ok date
      change Shortest G.matrix s t at ok
      have size : n < 2*(t.card+f) := by rw [ok.1.2]; omega
      obtain ⟨result,days⟩ := ih ok.1.1 size (i+1)
      simp only [drive,eq,response,Bool.false_eq_true,ite_false,result,work,bill,dates,
        date,count,visits,Driver.Log.terminal,List.map_cons,List.sum_cons,List.length_cons,
        List.cons_append,Prod.mk.injEq,true_and] at days ⊢
      exact ⟨by omega,
        congrArg (List.cons _) days⟩

/-- The same fuel and control prices as Outer.terminal. -/
theorem terminal {p : Backend} (fits : p.next = Calls.nextCode P)
    (h : Calls.Solves P G C) (hs : Independent G.matrix s) :
    let y := drive (Search.next G.matrix) (n/2+1) s
    Route G.matrix s y.1 y.2 ∧
    Outer.terminal p (board G s) = (board G y.2,work P G s y.1 + 3*y.1.length + 6) ∧
    dates P G s y.1 = visits s y.1 ++ [n/2] := by
  obtain ⟨run,times⟩ := loop h hs (f:=n/2+1) (by omega) 0
  refine ⟨drive_route _ (Search.spec G.matrix) hs (by omega),?_,times⟩
  simp only [Outer.terminal,fits,show (board G s).1.1 = n from rfl,
    fuel_eq,Cost.bind,Cost.repeatUntil,run,Prod.mk.injEq,true_and]
  omega

end Loop

/-! Sum the call costs using the exact number of days. -/

section Price

variable {n m : ℕ} {G : Instance (Fin n) (Fin m)} {s t : Selection m}
    {ts : List (Selection m)} {P : Calls.Service} {C : ℝ}

noncomputable def allowance (n m k : ℕ) (r : ℝ) :=
  (k : ℝ)*(m*Time.W n) + (k+r)*Time.scale n (1/4)

theorem fees (h : Calls.Solves P G C) (xs : List (Selection m))
    (ok : ∀ v ∈ xs, Independent G.matrix v) :
    ((xs.map (bill P G)).sum : ℝ) ≤
      (C+800) * allowance n m xs.length ((xs.map (reached P G)).sum : ℝ) := by
  induction xs with
  | nil => simp [allowance]
  | cons s xs ih =>
    have now := (measured h (ok s (by simp))).2.2
    have tail := ih (fun v hv => ok v (List.mem_cons_of_mem _ hv))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add]
    refine (add_le_add now tail).trans_eq ?_
    unfold Time.search allowance
    push_cast
    ring

noncomputable def budget (n d ν : ℕ) :=
  (ν : ℝ)*Time.mass d + ((n/2 : ℕ) : ℝ)

theorem days_le (r : Route G.matrix s ts t)
    (eq : dates P G s ts = visits s ts ++ [n/2]) :
    ((dates P G s ts).sum : ℝ) ≤ budget n ts.length t.card := by
  rw [eq,List.sum_append,List.sum_singleton,Nat.cast_add]
  exact add_le_add (harmonic r) le_rfl

theorem work_le (h : Calls.Solves P G C) (hs : Independent G.matrix s)
    (r : Route G.matrix s ts t) (eq : dates P G s ts = visits s ts ++ [n/2]) :
    (work P G s ts : ℝ) ≤ (C+800) * allowance n m (ts.length+1) (budget n ts.length t.card) := by
  have ok : ∀ v ∈ s::ts, Independent G.matrix v := by
    intro v hv
    rcases List.mem_cons.mp hv with same|later
    · exact same ▸ hs
    · exact r.valid v later
  refine (fees h _ ok).trans (mul_le_mul_of_nonneg_left ?_
    (add_nonneg h.nonnegative (by norm_num)))
  unfold allowance
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (add_le_add le_rfl (days_le r eq)) (Time.scale_nonneg _ _))

/-- A convenient linear times logarithmic bound, valid also for
a deficit of zero, for which the harmonic term vanishes. -/
theorem logarithmic (hn : 0 < n) (r : Route G.matrix s ts t) :
    budget n ts.length t.card ≤ n*Time.W n + ((n/2 : ℕ) : ℝ) := by
  have cap := r.capacity
  have length : ts.length ≤ n := by omega
  have card : 2*(t.card : ℝ) ≤ n := by exact_mod_cast r.optimal.1.bound
  have mass := (Time.mass_mono length).trans (Time.mass_le hn)
  have one := mul_le_mul_of_nonneg_left mass (Nat.cast_nonneg (α:=ℝ) t.card)
  have two := mul_le_mul_of_nonneg_right card (Time.W_nonneg n)
  unfold budget
  linarith only [one,two]

end Price

/-! A second, independent observation of chronological depth.
It uses the loop's stopping Boolean, and never reads the date field. -/

section Depth

open Ordered.Input

/-- Number of body calls in Cost.untilFrom, including a possible
last call whose Boolean interrupts the loop. -/
def depth {Q : Type} (p : ℕ × Q → Cost.Run (Q × Bool)) : ℕ → ℕ → Q → ℕ
  | 0,_,_ => 0
  | f+1,i,q =>
    let z := p (i,q)
    if z.1.2 then 1 else depth p f (i+1) z.1.1 + 1

variable {Q X Y V S W : Type}

/-- Interpreting the numeric endpoints does not change a stopping test. -/
theorem depth_lift (E : Rounds Q X Y V) (read : V → W) (f i : ℕ) (q : Daily Q V) :
    depth (E.lift read).body f i (q.1,marked read q.2) = depth E.body f i q := by
  induction f generalizing i q with
  | zero => rfl
  | succ f ih =>
    rw [depth,depth,E.lift_body]
    cases b : (E.body (i,q)).1.2 with
    | true => rfl
    | false =>
      simpa only [Bool.false_eq_true,ite_false] using
        congrArg Nat.succ (ih (i+1) (E.body (i,q)).1.1)

theorem depth_eq {E : Rounds Q X Y V} {M : HI.Model S V} {A : S → Prop}
    {R : E.Realization M A} {i : ℕ} {q : Q} (ok : R.before i q)
    (ready : M.Ready A i (R.view q)) (f : ℕ) (tag : HitMark V) (cold : tag.1 = false) :
    i + depth E.body f i ((M.width,M.inputs),q,tag) =
      elapsed (i+f) (E.segment M i f q tag).1.2 := by
  induction f generalizing i q tag with
  | zero => simp [depth,elapsed,cold,E.segment_zero]
  | succ f ih =>
    rw [depth]
    cases stop : (E.round ((i,M.width,M.inputs),q)).1.2.1 with
    | true =>
      rw [E.segment_hit M i f q tag stop]
      simp only [Rounds.body,stop,ite_true,elapsed,R.tag ok ready stop]
    | false =>
      obtain ⟨before,next⟩ := (R.round_spec ok ready).2 stop
      have step := ih before next _ stop
      rw [E.segment_next M i f q tag stop]
      simp only [Rounds.body,stop,Bool.false_eq_true,ite_false]
      rw [show i+(f+1) = i+1+f by omega]
      rw [← step,Nat.add_assoc i 1,Nat.add_comm 1]

variable {n m : ℕ} {G : Instance (Fin n) (Fin m)} {s : Selection m}
    {E : Calls.Engine Q X Y} {C : ℝ}

/-- Chronological depth counted at the actual initialized calendar. -/
def entered (E : Calls.Engine Q X Y) (G : Instance (Fin n) (Fin m)) (s : Selection m) :=
  depth E.visits.body (n/2) 0
    (dimensions G.matrix s,(E.init.run (board G s)).1,E.visits.lower.miss)

theorem readout (a : E.Starts G s C) : entered E G s = reached E.service G s := by
  let M := machine G.matrix s
  let q := (E.init.run (board G s)).1
  let d := dimensions G.matrix s
  let read := Names.decode n m
  have ready : M.Ready (valid G.matrix s) 0 (a.sim.view q) :=
    a.start.symm ▸ initial_ready G.matrix s
  have step := depth_eq a.ready ready (n/2) (E.visits.lift read).lower.miss rfl
  simp only [Nat.zero_add] at step
  have loop :
      depth (E.visits.lift read).body (n/2) 0 (d,marked read (q,E.visits.lower.miss)) =
      elapsed (n/2) ((E.visits.lift read).run (n/2,d,q)).1.2 := step
  rw [E.visits.lift_run] at loop
  rw [reached,(E.run_spec G s (n/2)).1]
  exact (depth_lift E.visits read (n/2) 0 (d,q,E.visits.lower.miss)).symm.trans loop

end Depth

/-! Instantiate the observations for the installed search methods. -/

def plant := Service.plant Desk.localLibrary (Forge.routine Desk.localLibrary)
def service := plant.engine.service
noncomputable def rate := 4*((↑(Amort.coefficient+1500000 : ℕ) : ℝ)+23001)+83

section Installed

variable {n m : ℕ} {G : Instance (Fin n) (Fin m)} {s : Selection m}
    {ts : List (Selection m)} {t : Selection m}

theorem working (G : Instance (Fin n) (Fin m)) (size : Schedule.Compact n m) :
    plant.Working (Amort.coefficient+1500000) G :=
  fun _ hs => ⟨_,Service.funded (Forge.works Amort.priced) size hs⟩

theorem raw (size : Schedule.Compact n m) (hs : Independent G.matrix s)
    (r : Route G.matrix s ts t) :
    (s::ts).map (entered plant.engine G) = dates service G s ts := by
  apply List.map_congr_left
  intro v hv
  have valid : Independent G.matrix v := by
    rcases List.mem_cons.mp hv with same|later
    · exact same ▸ hs
    · exact r.valid v later
  obtain ⟨_,a⟩ := working G size v valid
  exact readout (a.starts size)

/-- The exact last range of an arbitrary compact input, starting from
any independent selection. The count bound does not need a lower
bound on the distance at entry. -/
structure Final (G : Instance (Fin n) (Fin m)) (p : Backend)
    (s : Selection m) (ts : List (Selection m)) (t : Selection m) : Prop where
  route : Route G.matrix s ts t
  chosen : drive (Search.next G.matrix) (n/2+1) s = (ts,t)
  run : Outer.terminal p (board G s) = (board G t,work service G s ts + 3*ts.length + 6)
  flags : dates service G s ts = visits s ts ++ [n/2]
  counts : (s::ts).map (entered plant.engine G) = dates service G s ts
  sharp : (((s::ts).map (entered plant.engine G)).sum : ℝ) ≤ budget n ts.length t.card
  log : budget n ts.length t.card ≤ n*Time.W n + ((n/2 : ℕ) : ℝ)
  cost : (work service G s ts : ℝ) ≤
    (rate+800) * allowance n m (ts.length+1) (budget n ts.length t.card)

theorem final {p : Backend} (same : p.next = U1.methods.next)
    (size : Schedule.Compact n m) (hs : Independent G.matrix s) :
    ∃ ts t, Final G p s ts t := by
  have solves : Calls.Solves service G rate := (working G size).solves size
  have fits : p.next = Calls.nextCode service := same
  obtain ⟨r,run,times⟩ := terminal fits solves hs
  have counted := raw size hs r
  refine ⟨_,_,r,rfl,run,times,counted,?_,logarithmic size.npos r,work_le solves hs r times⟩
  rw [counted]
  exact days_le r times

end Installed

/-! The paper's arithmetic, applied to the sum of the actual calls.
Here allowance includes one extra unit per call in the day term. -/

section Asymptotics

variable {n m : ℕ} {G : Instance (Fin n) (Fin m)} {s t : Selection m}
    {ts : List (Selection m)} {p : Backend}

open Time

noncomputable def paper (n m : ℕ) :=
  (1+Real.sqrt n)*(m*Time.W n) + 3 * Time.scale n (5/4) * Time.W n

theorem Final.paper (h : Final G p s ts t) (hn : 0 < n) (len : ts.length ≤ Nat.sqrt n) :
    allowance n m (ts.length+1) (budget n ts.length t.card) ≤ paper n m := by
  have w := W_one hn
  have npos : (1:ℝ) ≤ n := by exact_mod_cast hn
  have cap := h.route.capacity
  have count : (↑(ts.length+1 : ℕ) : ℝ) ≤ 1+Real.sqrt n := by
    push_cast
    linarith only [below_sqrt len]
  have extra : (↑(ts.length+1 : ℕ) : ℝ) + ↑(n/2 : ℕ) ≤ n+1 := by
    exact_mod_cast (show ts.length+1+n/2 ≤ n+1 by omega)
  have day : (↑(ts.length+1 : ℕ) : ℝ) + budget n ts.length t.card ≤ 3*n*W n := by
    linarith only [extra,npos,h.log,le_mul_of_one_le_right (Nat.cast_nonneg n) w]
  unfold allowance GMP.Days.paper
  apply add_le_add (mul_le_mul_of_nonneg_right count (by positivity))
  refine (mul_le_mul_of_nonneg_right day (scale_nonneg _ _)).trans_eq ?_
  rw [show (5/4:ℝ) = 1 + 1/4 by norm_num,← scale_mul hn,scale_one]
  ring

theorem paper_core (size : Schedule.Compact n m) :
    paper n m ≤ 14*Time.core n m := by
  have hn := size.npos
  have w := W_nonneg n
  have left := mul_le_mul_of_nonneg_right
    (show 1+Real.sqrt n ≤ 2*Real.sqrt n by linarith only [sqrt_one hn])
    (show 0 ≤ (m:ℝ)*W n by positivity)
  have right := mul_le_mul_of_nonneg_right
    (mul_le_mul (show (n:ℝ) ≤ 4*m by exact_mod_cast size.reduced)
      (quarter_le_sqrt hn) (scale_nonneg _ _) (by positivity)) w
  unfold paper Time.core
  rw [show (5/4:ℝ) = 1 + 1/4 by norm_num,← scale_mul hn,scale_one]
  linarith only [left,right]

theorem Final.running (h : Final G p s ts t) (size : Schedule.Compact n m)
    (len : ts.length ≤ Nat.sqrt n) :
    ((Outer.terminal p (board G s)).2 : ℝ) ≤
      (14*(rate+800)+12)*Time.core n m := by
  have mult : 0 ≤ rate + 800 :=
    add_nonneg ((working G size).solves size).nonnegative (by norm_num)
  have paid := h.cost.trans (mul_le_mul_of_nonneg_left
    ((h.paper size.npos len).trans (paper_core size)) mult)
  have one := sqrt_one size.npos
  have base : Real.sqrt n ≤ Time.core n m := by
    have mw := one_le_mul_of_one_le_of_one_le
      (show (1:ℝ) ≤ m by exact_mod_cast size.mpos) (W_one size.npos)
    exact le_mul_of_one_le_left (Real.sqrt_nonneg _) mw
  rw [h.run]
  dsimp only
  push_cast
  linarith only [paid,one,base,below_sqrt len]

end Asymptotics

/-! Attach this refinement to the very same capped solver, without
changing its cost ledger or the terminal search method. -/

section Driver

variable {n m c : ℕ} {G : Instance (Fin n) (Fin m)} {a : Shelf.Programs} {C : ℝ}

def program (a : Shelf.Programs) := Shelf.backend a U1.methods

def prefixCost (a : Shelf.Programs) (G : Instance (Fin n) (Fin m)) :=
  (Greedy.routine.run (GMP.encode G)).2 +
  (Outer.short (Capped.wrap (program a)) (board G (Greedy.seed G))).2

structure Observed (a : Shelf.Programs) (G : Instance (Fin n) (Fin m))
    (z : Driver.Report m) : Prop where
  replay : Driver.Replay G.matrix (Policy.K n) (Capped.cap n) (Greedy.seed G) z
  entry : (Outer.short (Capped.wrap (program a)) (board G (Greedy.seed G))).1 =
    board G z.boundary
  last : Final G (Capped.wrap (program a)) z.boundary z.singles z.answer
  output : (Capped.reduced (program a)).run (GMP.encode G) =
    (GMP.mask z.answer,prefixCost a G + work service G z.boundary z.singles +
      3*z.singles.length + 9)

theorem observe (h : Capped.Implements (program a) c C) (size : Schedule.Compact n m)
    (G : Instance (Fin n) (Fin m)) : ∃ z, Observed a G z := by
  have laws := h.2 n m size.npos size.mpos size.reduced size.finite G
  obtain ⟨xs,s,_,steps,num,entry,_⟩ := laws.short (Greedy.lower G)
  have atEntry := Capped.long_of_layers steps num
  obtain ⟨ts,t,path⟩ := final (p:=Capped.wrap (program a)) rfl size atEntry.feasible
  refine ⟨⟨xs,s,ts,t⟩,⟨steps,num,path.route⟩,entry,path,?_⟩
  have seed : (Greedy.routine.run (GMP.encode G)).1 = board G (Greedy.seed G) :=
    (Greedy.routine_spec G).1
  simp only [Capped.reduced,Outer.reduced,reduceRun,Cost.bind,seed,entry,path.run,Cost.ret,
    prefixCost,Prod.mk.injEq,show (board G t).2 = GMP.mask t from rfl,true_and]
  omega

/-- The bound in the paper, expressed directly in terms of the body
calls, the initial deficit and the optimum in this very report. -/
theorem Observed.sharp {z : Driver.Report m} (h : Observed a G z) :
    let d := z.answer.card-z.boundary.card
    let rounds := (z.boundary::z.singles).map (entered plant.engine G)
    d ≤ Nat.sqrt n ∧ rounds.length = d+1 ∧
    rounds = visits z.boundary z.singles ++ [n/2] ∧
    rounds.sum ≤ (∑ i ∈ Finset.range d, z.answer.card/(i+1)) + n/2 ∧
    (rounds.sum : ℝ) ≤ (z.answer.card : ℝ)*Time.mass d + ((n/2 : ℕ) : ℝ) := by
  have len := (Days.replay h.replay).1
  dsimp only
  rw [← len]
  have eq := h.last.counts.trans h.last.flags
  refine ⟨h.replay.single_count,by rw [List.length_map,List.length_cons],eq,?_,h.last.sharp⟩
  rw [eq,List.sum_append,List.sum_singleton]
  exact Nat.add_le_add_right (integral h.last.route) _

end Driver

/-! Returning to arbitrary multigraph inputs. The last range is reached
only when the initial screen falls through and the reduced input is
nonempty. The quantities in the round estimate refer to that reduced
graph. The selected original labels are recovered by the real scatter. -/

section Original

open Execution Reduction.ArrayCode

variable {a : Shelf.Programs} {q : GraphicCode} {n m : ℕ} {G : Instance (Fin n) (Fin m)}
  {z : Driver.Report G.retained.card}

theorem restore (pos : 0 < G.retained.card) (run : Observed a G.pack.reduced z) :
    let x := GMP.encode G
    let u := (Capped.solver (program a)).run x
    u.1 = GMP.mask (G.pack.lift z.answer) ∧
    ((Capped.reduced (program a)).run (GMP.encode G.pack.reduced)).2 ≤ u.2 := by
  let f := (Capped.reduced (program a)).run
  have eq : (f (GMP.encode G.pack.reduced)).1 = GMP.mask z.answer :=
    congrArg Prod.fst run.output
  have sz : (f (GMP.encode G.pack.reduced)).1.size = G.retained.card :=
    by rw [eq,GMP.size_mask]
  have h := (compress_spec G).1
  have lifted := (export_spec (lift_spec G h (import_spec sz).1).1).1
  rw [eq,GMP.decode_mask] at lifted
  change (GMP.Compact.outer f (GMP.encode G)).1 = _ ∧
    (f (GMP.encode G.pack.reduced)).2 ≤ (GMP.Compact.outer f (GMP.encode G)).2
  constructor
  · unfold GMP.encode at eq ⊢
    simp only [GMP.Compact.outer,wrap,Cost.bind,Reduction.ArrayCode.finish,noSlots_eq G h,
      Cost.branch,pos.ne',decide_false,Bool.false_eq_true,ite_false,Cost.frame,h.graph,
      GMP.Compact.inside,eq,lifted]
  rw [GMP.Compact.exact G f (fun _ => sz)]
  unfold GMP.Compact.term GMP.encode
  simp only [pos.ne',ite_false]
  exact Nat.le_add_left _ _

/-- A branch that enters the last range on an unrestricted input.
The same real selection accounts for the output and all the days. -/
theorem branch (same : ∀ x, erase (q.base.eval x) = (Capped.solver (program a)).run x)
    (miss : Screen.probe (GMP.encode G) = none) (keep : 0 < G.retained.card)
    (run : Observed a G.pack.reduced z) :
    let x := GMP.encode G
    let e := (Screen.compile q).eval x
    e.1 = GMP.mask (G.pack.lift z.answer) ∧
    (Outer.terminal (Capped.wrap (program a)) (board G.pack.reduced z.boundary)).2 ≤
      e.2.length := by
  let x := GMP.encode G
  obtain ⟨v,_,test,_⟩ := Screen.front_spec G
  have flag : Screen.full n m v.card = false := by
    cases h : Screen.full n m v.card with
    | false => rfl
    | true => simp [Screen.probe,Screen.observe,test,h] at miss
  obtain ⟨_,_,expand⟩ := q.scalar_spec
  obtain ⟨out,low,_⟩ := expand x
  obtain ⟨lifted,original⟩ := restore keep run
  have base := same x
  dsimp only [erase] at base
  have size : (q.base.eval x).2.length = ((Capped.solver (program a)).run x).2 :=
    congrArg Prod.snd base
  rw [size] at low
  have value := out.trans ((congrArg Prod.fst base).trans lifted)
  dsimp only
  rw [Screen.execution]
  simp only [test,flag,Bool.false_eq_true,ite_false,List.length_append,List.length_cons]
  refine ⟨value,?_⟩
  refine le_trans ?_ (le_trans (original.trans low) ?_)
  · rw [run.output,run.last.run]
    dsimp only
    omega
  · unfold x
    omega

end Original

section Uniform

open Execution

/-- One installed program for all sizes. For every entry to the last
range, Observed.sharp gives the two harmonic bounds. Final.paper and
Final.running price that same run with the reached-day allowance. -/
theorem checked :
    ∃ (a : Shelf.Programs) (q : GraphicCode) (B : ℝ), 0 ≤ B ∧
      GMP.Solves (Capped.solver (program a)) ∧
      (∀ x, erase (q.base.eval x) = (Capped.solver (program a)).run x) ∧
      (∀ n m (G : Instance (Fin n) (Fin m)),
        ∃! z, (Screen.compile q).Executes (GMP.encode G) z ∧ Meets B G (erase z)) ∧
      (∀ n m (G : Instance (Fin n) (Fin m)), Schedule.Compact n m → ∃ z, Observed a G z) ∧
      ∀ n m (G : Instance (Fin n) (Fin m)), Screen.probe (GMP.encode G) = none →
        0 < G.retained.card → ∃ z, Observed a G.pack.reduced z ∧
          let e := (Screen.compile q).eval (GMP.encode G)
          e.1 = GMP.mask (G.pack.lift z.answer) ∧
          (Outer.terminal (Capped.wrap (program a)) (board G.pack.reduced z.boundary)).2 ≤
            e.2.length := by
  obtain ⟨a,_,_,pos,ok⟩ := Shelf.assemble Records.short_program Press.two_name_program
    Third.three_name_program Sunrise.plain_program Sunrise.packed_program
  have law := Shelf.implementation U1.nonneg pos U1.correct ok
  have solved : GMP.Solves (Capped.solver (program a)) := Capped.solves law
  obtain ⟨r,same⟩ := Execution.traces (Capped.solver (program a))
  obtain ⟨q,rfl⟩ := Execution.Code.realize r
  obtain ⟨C,nn,valid⟩ := (solves_iff _).mp solved
  obtain ⟨K,_,scalar⟩ := q.scalar_spec
  have positive : 0 ≤ K*C := mul_nonneg (Nat.cast_nonneg _) nn
  refine ⟨a,q,Screen.factor+K*C,add_nonneg Screen.factor_nonneg positive,
    solved,same,?_,fun _ _ G sz => observe law sz G,?_⟩
  · intro n m G
    have fixed := valid n m G
    rw [← same] at fixed
    obtain ⟨out,_,upper⟩ := scalar (GMP.encode G)
    have paid : Meets (K*C) G (erase (q.eval (GMP.encode G))) := by
      refine ⟨?_,?_,?_⟩
      · simp only [erase,out]; exact fixed.1
      · simp only [erase,out]; exact fixed.2.1
      rw [mul_assoc]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left fixed.2.2 (Nat.cast_nonneg _))
      change ((q.eval (GMP.encode G)).2.length : ℝ) ≤
        K * ((q.base.eval (GMP.encode G)).2.length : ℝ)
      exact_mod_cast upper
    simp only [Execution.Code.executes_iff]
    exact ⟨_,⟨rfl,Screen.benefit G positive q paid⟩,fun _ h => h.1.symm⟩
  · intro n m G miss keep
    have size : Schedule.Compact G.active.card G.retained.card :=
      ⟨G.active_pos keep,keep,G.active_le_four,G.retained_le_fourth⟩
    obtain ⟨z,h⟩ := observe law size G.pack.reduced
    exact ⟨z,h,branch same miss keep h⟩

end Uniform

#print axioms checked
#print axioms Observed.sharp
#print axioms Final.running

end GMP.Days
