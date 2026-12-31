import NR53.InitLabWidthTotals
import NR53.InitLabWidthSearch
import NR53.InitLabTrack
import NR53.Charge
import NR53.UncutSurface

/-! One read of a slot performs a paid search in the bank and then inspects the lower endpoint of the selected interval. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look.ScanEnv.Initial.Width
open Finset Archive.Wide Branched.Refill.Fast Branched.Refill.Fast.Frozen
variable {F X Y : Type} [Field F] [DecidableEq F]
  {n m i j k t d r u v : ℕ} {b : Bank F} {s : Seed F} {G : Mem (Pile F)}
  {I : Type*} {T W : I → ℝ} {x : I → X}

abbrev Slice (F : Type) := Args F × ℕ
abbrev Probe (F : Type) := Slice F × ℕ

theorem fixed_length {p : X → Args F} {i : X → ℕ} (q : Fixed F p) (l : Fixed F i) :
    Fixed F (fun z => lengthAt (p z) (i z)) :=
  (q.snd.fst.get l).snd.fst.dec (.num 1)

theorem fixed_indicator {p : X → Args F} {i j : X → ℕ}
    (q : Fixed F p) (l : Fixed F i) (u : Fixed F j) :
    Fixed F (fun z => indicator (p z) (i z) (j z)) :=
  (((q.snd.fst.get l).snd.snd.get (u.inc (.num 1))).snd.fst.eq l).by_test (.num 1) (.num 0)

theorem fixed_head {p : X → Args F} {i : X → ℕ} (q : Fixed F p) (l : Fixed F i) :
    Fixed F (fun z => headCount (p z) (i z)) :=
  ((Fixed.num 0).lt (q.snd.fst.get l).snd.fst |>.both ((q.fst.snd.get l).eq l)).branch
    (.num 1) (.num 0) |>.congr fun _ => by simp only [headCount,Bool.and_eq_true,decide_eq_true_eq]

theorem fixed_extent {p : X → Args F} (q : Fixed F p) :
    Fixed F (fun z => extent (p z)) :=
  ((q.fst.fst.lt q.snd.snd.fst.fst).by_test q.fst.fst q.snd.snd.fst.fst).congr
    fun _ => by unfold extent;split <;> omega

theorem fixed_slots {p : X → Bank F} (q : Fixed F p) :
    Fixed F (fun z => slots (p z)) :=
  (Fixed.num 2).times (q.fst.snd.inc (.num 1))

theorem paid_slot (a : I → Probe F) :
    Paid F a (fun i => slot (a i).1.1.2.2 (a i).1.2 (a i).2)
      (fun i => (Frozen.unit (a i).1.1.2.2:ℝ)) := by
  have h : Budget (fun i => (Frozen.unit (a i).1.1.2.2:ℝ)) :=
    fun i => Nat.one_le_cast.mpr (unit_pos _)
  have q := Fixed.var (F:=F) (X:=Probe F)
  have r := ((q.fst.fst.snd.snd.pair q.fst.snd).pair (q.snd.inc (.num 1))).paid a h
  have t := r.seq (pay_which _)
  have z := Fixed.var (F:=F) (X:=Probe F × ℕ)
  have m := (fixed_cell z.fst.fst.fst.snd.snd z.snd z.fst.fst.snd).fst.snd.fst.fst
  have b := (m.lt (z.fst.snd.inc (.num 1))).by_test (.num 1) (.num 0)
  exact (Paid.input.pair t).thenFixed (((Fixed.num 2).times z.snd).inc b) h

/-! Charge the outer binary search for each label boundary separately from the search performed by each comparison. -/
def side (q : Probe F) := wall (lengthAt q.1.1 q.1.2) (slot q.1.1.2.2 q.1.2) q.2
def probeCost (q : Slice F) := logFactor (lengthAt q.1 q.2)*Frozen.unit q.1.2.2

theorem probe_pos (q : Slice F) : 1 ≤ probeCost q :=
  Nat.mul_pos (logFactor_pos _) (unit_pos _)

theorem paid_side (a : I → Probe F) :
    Paid F a (fun i => side (a i)) (fun i => (probeCost (a i).1:ℝ)) := by
  let W := fun i => (Frozen.unit (a i).1.1.2.2:ℝ)
  have h : Budget W := fun i => Nat.one_le_cast.mpr (unit_pos _)
  have y := Fixed.var (F:=F) (X:=Probe F)
  have q := fixed_length y.fst.fst y.fst.snd
  let x := fun i : I × ℕ => (a i.1,i.2)
  have g : Budget (fun i : I × ℕ => W i.1) := fun i => h i.1
  have z := Fixed.var (F:=F) (X:=Probe F × ℕ)
  have m := z.snd.lt (z.fst.seq q)
  have r : Fixed F (fun t : Probe F × ℕ => decide (lengthAt t.1.1.1 t.1.1.2 ≤ t.2)) :=
    m.neg.congr (fun _ => by apply Bool.eq_iff_iff.mpr; simp)
  have t := (z.fst.fst.pair z.snd).paid x g
  have u := t.seq (paid_slot _)
  have v := (r.paid x g).pair (u.pair (z.fst.snd.paid x g))
  have j := Fixed.var (F:=F) (X:=Bool × ℕ × ℕ)
  have p := v.thenFixed (j.fst.either (j.snd.fst.lt j.snd.snd).neg) g
  have b := Bisect.paid (a:=a) (f:=fun i => Archive.stopAt (lengthAt (a i).1.1 (a i).1.2)
    (fun j => !decide (slot (a i).1.1.2.2 (a i).1.2 j < (a i).2))) h q p
  simpa only [side,wall,Archive.cut,probeCost,Nat.cast_mul,W] using b

theorem paid_cell (a : I → Probe F) :
    Paid F a (fun i => cellCount (a i).1.1 (a i).1.2 (a i).2)
      (fun i => (probeCost (a i).1:ℝ)) := by
  have h : Budget (fun i => (probeCost (a i).1:ℝ)) :=
    fun i => Nat.one_le_cast.mpr (probe_pos _)
  have q := Fixed.var (F:=F) (X:=Probe F)
  have l := paid_side a
  have e := ((q.fst.pair (q.snd.inc (.num 1))).paid a h).seq (paid_side _)
  have p := (Paid.input.fst.pair l).pair e
  have z := Fixed.var (F:=F) (X:=(Slice F × ℕ) × ℕ)
  exact p.thenFixed ((z.snd.dec z.fst.snd).times
    (fixed_indicator z.fst.fst.fst z.fst.fst.snd z.fst.snd)) h

/-! Sum a nonnegative integer statistic by a loop, deriving the budget from its count and the cost bound of one summand. -/
theorem paid_sum {N : I → ℕ} {f : I → ℕ → ℕ} (h : Budget T) (w : Budget W)
    (b : ∀ i, (N i:ℝ)*W i ≤ T i) (q : Paid F x N T)
    (u : Paid F (fun j : NR53.Tick N => (x j.1,j.2.val))
      (fun j => f j.1 j.2.val) (fun j => W j.1)) :
    Paid F x (fun i => ∑ j ∈ range (N i), f i j) T := by
  let s := fun i j => ∑ k ∈ range j, f i k
  apply Paid.loop (s:=s) h w 1 (fun i => by simpa using b i) q
  · exact ((Fixed.num 0).paid _ h).congr fun _ => (sum_range_zero _).symm
  let r := fun j : NR53.Tick N => ((x j.1,j.2.val),s j.1 j.2.val)
  have y := Paid.input (a:=r) (F:=F) (T:=fun j => W j.1)
  have z := y.snd.pair (y.fst.seq u)
  exact (z.thenFixed (Fixed.left.inc Fixed.right) (fun j => w j.1)).congr
    fun j => (sum_range_succ _ _).symm

/-! For each live axis charge one pass through its compressed labels. The visible pins use a separate linear pass, including axes outside the bank. -/
def cost (p : Args F) (B : ℕ) := p.1.1 + extent p*(slots p.2.2*B) + 1

theorem paid_axis (a : I → Slice F) (B : I → ℕ)
    (b : ∀ i, probeCost (a i) ≤ B i) :
    Paid F a (fun i => axisCount (a i).1 (a i).2)
      (fun i => ((slots (a i).1.2.2*B i:ℕ):ℝ)) := by
  let n := fun i => slots (a i).1.2.2
  have q : Budget (fun i => (probeCost (a i):ℝ)) :=
    fun i => Nat.one_le_cast.mpr (probe_pos _)
  have h : Budget (fun i => ((n i*B i:ℕ):ℝ)) := by
    intro i
    apply Nat.one_le_cast.mpr
    exact Nat.mul_pos (by unfold n slots;omega) ((probe_pos _).trans (b i))
  have z := Fixed.var (F:=F) (X:=Slice F)
  exact paid_sum (f:=fun i => cellCount (a i).1 (a i).2) h q
    (fun i => by rw [← Nat.cast_mul];exact Nat.cast_le.mpr (Nat.mul_le_mul_left _ (b i)))
    ((fixed_slots z.fst.snd.snd).paid a h)
    (paid_cell (fun j : NR53.Tick n => (a j.1,j.2.val)))

theorem paid_total (a : I → Args F) (B : I → ℕ) (e : ∀ i, 0 < B i)
    (b : ∀ i j, j < (a i).1.1 → probeCost (a i,j) ≤ B i) :
    Paid F a (fun i => total (a i)) (fun i => (cost (a i) (B i):ℝ)) := by
  let n := fun i => extent (a i)
  let m := fun i => (a i).1.1
  let w := fun i => slots (a i).2.2*B i
  have q : Budget (fun i => (w i:ℝ)) :=
    fun i => Nat.one_le_cast.mpr (Nat.mul_pos (by unfold slots;omega) (e i))
  have h : Budget (fun i => (cost (a i) (B i):ℝ)) :=
    fun i => Nat.one_le_cast.mpr (Nat.succ_pos _)
  have z := Fixed.var (F:=F) (X:=Args F)
  have r := Fixed.var (F:=F) (X:=Slice F)
  have d : ∀ i, (n i:ℝ)*w i ≤ cost (a i) (B i) := by
    intro i
    rw [← Nat.cast_mul]
    exact Nat.cast_le.mpr ((Nat.le_add_left _ _).trans (Nat.le_succ _))
  have u := paid_sum (f:=fun i => axisCount (a i)) h q d ((fixed_extent z).paid a h)
    (paid_axis (fun j : NR53.Tick n => (a j.1,j.2.val)) (fun j => B j.1)
      (fun j => b _ _ (j.2.isLt.trans_le (min_le_left _ _))))
  have t : Budget (fun _ : I => (1:ℝ)) := fun _ => le_rfl
  have v : ∀ i, (m i:ℝ)*1 ≤ cost (a i) (B i) := by
    intro i
    rw [mul_one]
    exact Nat.cast_le.mpr ((Nat.le_add_right _ _).trans (Nat.le_succ _))
  have f := paid_sum (f:=fun i => headCount (a i)) h t v (z.fst.fst.paid a h)
    ((fixed_head r.fst r.snd).paid (fun j : NR53.Tick m => (a j.1,j.2.val)) (fun _ => le_rfl))
  exact (u.pair f).thenFixed (Fixed.left.inc Fixed.right) h

/-! The stored input capacity bounds the number of search intervals. Both search depths are logarithmic in the analytical column bound, which is never read by the program. -/
section
open Phys Phys.Uncut Phys.Uncut.Timeline Phys.Uncut.Timeline.Track
variable {a : Track F} {N : ℕ}

def budget (N : ℕ) := (11*logFactor N)*(20*logFactor N)

theorem budget_pos (N : ℕ) : 0 < budget N :=
  Nat.mul_pos (Nat.mul_pos (by decide) (logFactor_pos _))
    (Nat.mul_pos (by decide) (logFactor_pos _))

theorem log_bank (h : a.Sound) (c : a.cols ≤ N) (r : Primitive s a.wide (thin a.start).2)
    (l : Archive.Wide.capacity s ≤ 10000*N*a.high) :
    Frozen.unit s.1.1 ≤ 20*logFactor N := by
  have y := (r.limit.trans l).trans (Nat.mul_le_mul_left _ (h.fit.fit.trans c))
  have f : s.1.1.1.2+2 ≤ 2^14*(N+2)^2 := by nlinarith
  have g : N+2 < 2^(logFactor N+1) := Nat.lt_pow_succ_log_self (by decide) _
  have w := f.trans_lt (Nat.mul_lt_mul_of_pos_left
    (Nat.pow_lt_pow_left g (by decide : (2:ℕ) ≠ 0)) (by decide : (0:ℕ) < 2^14))
  rw [← pow_mul,← pow_add] at w
  have t : logFactor s.1.1.1.2 < 14+(logFactor N+1)*2 := Nat.log_lt_of_lt_pow (by omega) w
  unfold Frozen.unit
  have := logFactor_pos N
  omega

theorem probe_le (h : a.Sound) (c : a.cols ≤ N) (g : Cruise.initialMass a ≤ 10*N)
    (r : Primitive s a.wide (thin a.start).2)
    (l : Archive.Wide.capacity s ≤ 10000*N*a.high) (i : ℕ) (v : i < a.wide) :
    probeCost (args (a.launch,s),i) ≤ budget N := by
  have t : lengthAt (args (a.launch,s)) i ≤ 10*N :=
    (Nat.sub_le _ 1).trans ((height_limit h ⟨i,v⟩).trans g)
  exact Nat.mul_le_mul (logFactor_scale t) (log_bank h c r l)

theorem cost_le (h : a.Sound) (c : a.cols ≤ N) (g : Cruise.initialMass a ≤ 10*N)
    (r : Primitive s a.wide (thin a.start).2)
    (l : Archive.Wide.capacity s ≤ 10000*N*a.high) :
    cost (args (a.launch,s)) (budget N) ≤ 4400001*totalWork a.high N a.window := by
  let p := args (a.launch,s)
  have e : extent p * slots p.2.2 ≤ 2*Archive.Wide.capacity s := by
    have b : extent p ≤ s.1.1.1.1 := min_le_right _ _
    change extent p * (2*(s.1.1.1.2+1)) ≤ _
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ b).trans r.area)
  have f := track_bounds h c g
  have d : a.high*N*logFactor N^2 ≤ totalWork a.high N a.window :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (logFactor_pos _) (by decide : 2 ≤ 3))).trans
      f.volume_le
  have b : extent p*(slots p.2.2*budget N) ≤ 4400000*totalWork a.high N a.window := by
    rw [← Nat.mul_assoc]
    refine (Nat.mul_le_mul_right _ (e.trans (Nat.mul_le_mul_left _ l))).trans ?_
    rw [show 2*(10000*N*a.high)*budget N = 4400000*(a.high*N*logFactor N^2) by unfold budget;ring]
    exact Nat.mul_le_mul_left _ d
  have w : p.1.1+1 ≤ totalWork a.high N a.window :=
    f.axes.trans (f.tall.trans ((base_volume ..).trans f.volume_le))
  change p.1.1 + extent p*(slots p.2.2*budget N) + 1 ≤ _
  omega

/-! Recover an internal width from the launch and exact pivot mass. It is large enough for every controller bound and at most the external width. -/
abbrev Input (F : Type) := Launch F × Seed F

def width (a : Track F) := max a.cols ((Cruise.initialMass a+9)/10)

theorem wide (a : Track F) : a.cols ≤ width a := le_max_left _ _
theorem enough (a : Track F) : Cruise.initialMass a ≤ 10*width a := by
  unfold width
  omega

theorem upper (c : a.cols ≤ N) (g : Cruise.initialMass a ≤ 10*N) : width a ≤ N := by
  unfold width
  omega

theorem total_mono (a : Track F) (c : a.cols ≤ N) (g : Cruise.initialMass a ≤ 10*N) :
    totalWork a.high (width a) a.window ≤ totalWork a.high N a.window := by
  have u := upper c g
  exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ u))
    (Nat.pow_le_pow_left (logFactor_mono u) _)

theorem fixed_args (F : Type) [Field F] [DecidableEq F] :
    Fixed F (args (F:=F)) := by
  have q := Fixed.var (F:=F) (X:=Input F)
  have x := q.fst.snd.fst
  exact (q.fst.fst.snd.fst.pair x.fst.fst.fst.fst.snd.fst).pair
    (x.snd.pair q.snd.fst.fst)

theorem fixed_round (F : Type) [Field F] [DecidableEq F] :
    Fixed F (fun z : ℕ × ℕ => max z.1 ((z.2+9)/10)) := by
  have x := Fixed.var (F:=F) (X:=ℕ × ℕ)
  have d := (x.snd.inc (.num 9)).quot (.num 10)
  exact ((x.fst.lt d).by_test d x.fst).congr (by intro z;split <;> omega)

theorem paid_width (A : I → Track F) (S : I → Seed F) (U : I → ℕ)
    (h : ∀ i, (A i).Sound) (c : ∀ i, (A i).cols ≤ U i)
    (g : ∀ i, Cruise.initialMass (A i) ≤ 10*U i)
    (r : ∀ i, Primitive (S i) (A i).wide (thin (A i).start).2)
    (l : ∀ i, Archive.Wide.capacity (S i) ≤ 10000*U i*(A i).high) :
    Paid F (fun i => ((A i).launch,S i)) (fun i => width (A i))
      (fun i => (totalWork (A i).high (U i) (A i).window:ℝ)) := by
  let z := fun i => ((A i).launch,S i)
  have b : Budget (fun i => (totalWork (A i).high (U i) (A i).window:ℝ)) :=
    fun i => Nat.one_le_cast.mpr (track_bounds (h i) (c i) (g i)).total_one
  have y := paid_total (fun i => args (z i)) (fun i => budget (U i))
    (fun _ => budget_pos _) (fun i => probe_le (h i) (c i) (g i) (r i) (l i))
  have w := ((fixed_args F).paid z b).seq (y.grow 4400001 (fun i => by
    rw [← Nat.cast_mul]
    exact Nat.cast_le.mpr (cost_le (h i) (c i) (g i) (r i) (l i))))
  have p : Paid F z (fun i => Cruise.initialMass (A i))
      (fun i => (totalWork (A i).high (U i) (A i).window:ℝ)) :=
    w.congr fun i => mass_eq (r i)
  exact (Paid.input.fst.fst.fst.snd.pair p).thenFixed (fixed_round F) b

/-! A uniform program extracts the internal width from only the input pair. The analytical width occurs exclusively in the budget and validity proof. -/
theorem program (F : Type) [Field F] [DecidableEq F] :
    ∃ (p : Code F (Input F) ℕ) (C : ℕ),
      ∀ {a : Track F} {s : Seed F} {N : ℕ}, a.Sound → a.cols ≤ N →
      Cruise.initialMass a ≤ 10*N → Primitive s a.wide (thin a.start).2 →
      Archive.Wide.capacity s ≤ 10000*N*a.high →
      (p.run (a.launch,s)).1 = width a ∧
      (p.run (a.launch,s)).2 ≤ C*totalWork a.high N a.window := by
  let V := {x : Track F × Seed F × ℕ // x.1.Sound ∧ x.1.cols ≤ x.2.2 ∧
    Cruise.initialMass x.1 ≤ 10*x.2.2 ∧ Primitive x.2.1 x.1.wide (thin x.1.start).2 ∧
    Archive.Wide.capacity x.2.1 ≤ 10000*x.2.2*x.1.high}
  obtain ⟨p,C,y⟩ := paid_width (fun x : V => x.val.1) (fun x => x.val.2.1)
    (fun x => x.val.2.2) (fun x => x.property.1) (fun x => x.property.2.1)
    (fun x => x.property.2.2.1) (fun x => x.property.2.2.2.1) (fun x => x.property.2.2.2.2)
  refine ⟨p,C,?_⟩
  intro a s N h c g r l
  have z := y ⟨(a,s,N),h,c,g,r,l⟩
  refine ⟨z.1,?_⟩
  apply Nat.cast_le (α:=ℝ) |>.mp
  rw [Nat.cast_mul]
  exact z.2

/-! Compose the recovered width with the original scan initialization in the same execution. The returned width is available to subsequent controllers. -/
section
open Skew Skew.Hubs Wedge

def combine (p : Code F (Input F) ℕ) (q : Code F (LaunchIn F) (FirstPlan F)) :
    Code F (Input F) (ℕ × FirstPlan F) :=
  .seq (.pair .fst p) (.pair .snd q)

theorem combine_run (p : Code F (Input F) ℕ) (q : Code F (LaunchIn F) (FirstPlan F))
    (x : Input F) :
    (combine p q).run x =
      (((p.run x).1,(q.run (x.1,(p.run x).1)).1),(p.run x).2+(q.run (x.1,(p.run x).1)).2) := by
  simp only [combine,Code.run,zero_add]

theorem within (h : a.Sound) (c : a.cols ≤ N) (g : Cruise.initialMass a ≤ 10*N) :
    Bounds a.start a.wide (44*(a.high*width a)) (10*width a) a.high N a.window := by
  have b := track_bounds h (wide a) (enough a)
  have u := upper c g
  exact ⟨b.axes.trans u,b.rows,b.side.trans u,b.stack,Nat.mul_le_mul_left _ u,
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ u),b.live⟩

theorem stops (h : a.Sound) {π : Alarm.Relay.Scan F} {c : ℕ} (e : Alarm.Relay.Performs π c) :
    a.stops ≤ 44*(a.high*width a) := counted_stops h e (wide a) (enough a)

end

/-! Only entries of zero total price are needed at initialization. Exposure at time zero identifies the stored frame with the input grid on this range. -/
theorem picture (h : Exposed a) : Held.Online.Picture (a.frame 0) a.grid := by
  have q : a.pos 0 = 0 := by simp [Track.pos,Uncut.widthAt]
  rw [Track.frame,q]
  exact (h.valid.preserve (Nat.zero_le _)).2

theorem exposed_screen (h : Exposed a) :
    readLit ((thin a.start).1.1,a.grid) = litData a.start.1.1 := by
  have y : Scope.Drawn a.capacity a.start.1.1 (a.frame 0) := h.shown 0 (Nat.zero_le _)
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))
  let d := a.start.1.1.1.1
  change rectangle d.1.2 d.1.1 (filtered ((thin a.start).1.1,a.grid)) =
    rectangle d.1.2 d.1.1 (trimCell d a.start.1.1.1.2)
  funext i j
  by_cases r : i < d.1.2
  · by_cases u : j < d.1.1
    · rw [rectangle_in _ r u,rectangle_in _ r u]
      let v := a.start.1.1.1.2
      change (if v i + v j = 0 then
        (if d.2.1 i = d.2.1 j then 0 else a.grid (i+1) (j+1)) else 0) =
        if v i + v j = 0 then d.2.2.1 i j else 0
      split
      next e =>
        have g := y.entry i r j u e
        rw [picture h _ ((Nat.succ_lt_succ r).trans_le y.rows)
          _ ((Nat.succ_lt_succ u).trans_le y.cols)] at g
        exact g
      rfl
    simp [rectangle,tab,r,u]
  simp [rectangle,tab,r]

/-! Initialize the complete controller from an exposed trajectory, proving the costs of reading the frame, setting up clocks and reserving the initial credit together. -/
section
open Skew Skew.Hubs Wedge

set_option maxHeartbeats 1000000 in
theorem starter (F : Type) [Field F] [DecidableEq F] (p : Scanner F) :
    ∃ (r : Code F (LaunchIn F) (FirstPlan F)) (C : ℕ),
      ∀ {a : Track F} {N : ℕ} {U H : Type} [Fintype U] {D : Family F (Fin a.wide) U}
      {R : Hubs D H} {P : H → FamilyOut F (Fin a.wide)} (w : Look R a.start P),
      Exposed a → a.cols ≤ N → Cruise.initialMass a ≤ 10*N →
      let t := r.run (a.launch,N)
      Funded p w (44*(a.high*N)) (10*N) a.capacity a.ranking t.1 t.2
        (C*totalWork a.high N a.window) := by
  obtain ⟨K,b,t⟩ := fixed_unpack F
  obtain ⟨r,A,h⟩ := boot_program F
  obtain ⟨q,C,g⟩ := Initial.clock_program F
  refine ⟨b.seq ((bootCode r).seq q), K+((A+C)*227+initialFactor p),?_⟩
  intro a N U H _ D R P w z c m
  let n := a.wide
  let k := 44*(a.high*N)
  let d := 10*N
  have y := track_bounds z.toSound c m
  have e : (thin a.start).1.1.1.1.1.1 = n := w.state.root.data.length
  obtain ⟨f,u⟩ := h ((thin a.start).1.1,a.grid)
  simp only [boot,exposed_screen z,e] at f u
  obtain ⟨⟨l,S,j,o,r'⟩,g'⟩ := g (w.initialized a.ranking) z.order y.stack k a.capacity
  simp only [Code.run,(t _).1,unpack_eq,boot_run,prep,f]
  refine ⟨l,S,j,o,?_⟩
  have v : (r.run ((thin a.start).1.1,a.grid)).2 +
      (q.run (prep a.start n k d a.capacity a.ranking,
        priorState (Front.seed (litData a.start.1.1) (logFactor n)))).2 ≤
      (A+C)*rawCost a.start n k d := by
    rw [Nat.add_mul]
    exact Nat.add_le_add (u.trans (Nat.mul_le_mul_left _ (Nat.le_add_left ..)))
      (g'.trans (Nat.mul_le_mul_left _ (Nat.le_add_right ..)))
  rw [Nat.add_mul,add_assoc,Nat.add_mul,Nat.mul_assoc (A+C)]
  exact Nat.add_le_add ((t _).2.trans (Nat.le_mul_of_pos_right _ y.total_one))
    (Nat.add_le_add (v.trans (Nat.mul_le_mul_left _ y.raw_bound)) (y.reserve p w _ r'))

/-! Launch with an implicit width. Full trajectory exposure supplies every matrix cell needed by the initialization, even when the launch omits non-tight entries. -/
theorem exposed (F : Type) [Field F] [DecidableEq F] (p : Scanner F) :
    ∃ (q : Code F (Input F) (ℕ × FirstPlan F)) (C : ℕ),
      ∀ {a : Track F} {s : Seed F} {N : ℕ} {U H : Type} [Fintype U]
      {D : Family F (Fin a.wide) U} {R : Hubs D H} {P : H → FamilyOut F (Fin a.wide)}
      (w : Look R a.start P), Exposed a → a.cols ≤ N → Cruise.initialMass a ≤ 10*N →
      Primitive s a.wide (thin a.start).2 → Archive.Wide.capacity s ≤ 10000*N*a.high →
      let t := q.run (a.launch,s)
      t.1.1 = width a ∧ Funded p w (44*(a.high*width a)) (10*width a) a.capacity
        a.ranking t.1.2 t.2 (C*totalWork a.high N a.window) := by
  obtain ⟨r,C,j⟩ := program F
  obtain ⟨q,D,k⟩ := starter F p
  refine ⟨combine r q,C+D,?_⟩
  intro a s N U H _ d R P w h c g u l
  obtain ⟨e,t⟩ := j h.toSound c g u l
  obtain ⟨z,S,f,m,b⟩ := k w h (wide a) (enough a)
  simp only [combine_run,e]
  refine ⟨trivial,z,S,f,m,?_⟩
  rw [Nat.add_mul,add_assoc]
  exact Nat.add_le_add t (b.trans (Nat.mul_le_mul_left _ (total_mono a c g)))

end

end

end NR53.Front.Look.ScanEnv.Initial.Width
