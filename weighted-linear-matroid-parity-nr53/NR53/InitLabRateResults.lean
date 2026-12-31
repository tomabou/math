import NR53.InitLabRatePhysical
import NR53.InitLabRateBoundary
import NR53.InitLabRateView
import NR53.DepthInitScan
import NR53.SpeedFlowOrder
import NR53.DepthInitLemma
import NR53.Charge

/-! The union of boundary searches and exception positions plus successors contains every genuine command address. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look.ScanEnv.Initial.Rates
open Finset Classical Skew Skew.Hubs Wedge
open Phys Phys.Bands Phys.Uncut Phys.Uncut.Timeline Phys.Uncut.Timeline.Track
open Reserve Reserve.Strand OrderTree
variable {F X Y : Type} [Field F] [DecidableEq F]
  {I : Type*} {T : I → ℝ} {r : I → X} {n m i j k t d : ℕ}
  {U H : Type} [Fintype U] {D : Family F (Fin n) U}
  {R : Hubs D H} {x old : Cabinet F} {P : H → FamilyOut F (Fin n)}
  {w : Look R x P} {v : Look w.peel.hubs (hopBack x) w.peel.parts}
  {A B : PriceIndex} {e : Reserve.Shelf} {s : Finset (Fin n)}
open Alarm.Segments

def source (p : Change) : Proposal := (p,edges (prepare p),choices p)

def count (u : Proposal) := span u.1 + 6*u.2.2.1
def target (u : Proposal) (k : ℕ) :=
  if k < span u.1 then u.2.1 k else twice u.1 u.2.2 (k-span u.1)

def commandsAt (p : Change) := cuts p.1.1.1 (oldCol p) (newCol p)

theorem Valid.covers {p : Change} (h : Valid p) (e : i ∈ commandsAt p) :
    ∃ k < count (source p), target (source p) k = i := by
  have reach (k) (a : k < 6*(choices p).1) (b : twice p (choices p) k = i) :
      ∃ j < count (source p), target (source p) j = i := by
    refine ⟨k+span p,?_,?_⟩
    · change k + span p < span p + 6*(choices p).1
      omega
    change (if k+span p < span p then _ else twice p (choices p) (k+span p-span p)) = i
    rwa [ite_eq_right (by omega),Nat.add_sub_cancel]
  have jump (a : i = 0 ∨ zone (prepare p) (i-1) < zone (prepare p) i) :
      ∃ j < count (source p), target (source p) j = i := by
    obtain ⟨k,u,w⟩ := h.jump (mem_range.mp (mem_filter.mp e).1) a
    refine ⟨k,lt_of_lt_of_le u (Nat.le_add_right _ _),?_⟩
    rw [target,ite_eq_left (show k < span (source p).1 from u)]
    exact w
  obtain ⟨u,b⟩ := mem_filter.mp e
  have g := mem_range.mp u
  by_cases z : i = 0
  · exact jump (.inl z)
  by_cases r : i ∈ tagged p
  · obtain ⟨k,a,l⟩ := h.tag r
    exact reach k (by omega) (by rwa [twice,ite_eq_left a])
  by_cases t : i-1 ∈ tagged p
  · obtain ⟨k,a,l⟩ := h.tag t
    apply reach (k+3*(choices p).1) (by omega)
    rw [twice,ite_eq_right (by omega),Nat.add_sub_cancel,l]
    omega
  apply jump
  refine .inr (lt_of_le_of_ne (h.sorted.inc (i-1) i (by omega) g) ?_)
  intro a
  have f := (b.resolve_left z).resolve_right (not_not.mpr (h.sorted.safe i g r))
  exact f (h.sorted.same i g (i-1) (by omega) r t a.symm)

theorem Valid.amount {p : Change} (h : Valid p) : (commandsAt p).card ≤ count (source p) := by
  have l : commandsAt p ⊆ (range (count (source p))).image (target (source p)) := by
    intro i e
    obtain ⟨k,u,v⟩ := h.covers e
    exact mem_image.mpr ⟨k,mem_range.mpr u,v⟩
  exact (card_le_card l).trans (card_image_le.trans (card_range _).le)

/-! Reading a speed at any given position takes constant work. The ordinary initialization and the special case of identical old and new rates use the same readers. -/
theorem read_row {l : X → Layout} {a : X → PriceIndex}
    (q : Fixed F l) (g : Fixed F a) : Reads F (fun x => rowRate (l x) (a x)) := by
  have z := Fixed.var (F:=F) (X:=X × ℕ)
  exact (z.snd.eq (z.fst.seq q).fst.snd).by_test (.int (-1))
    (fixed_axisSlope (z.fst.seq g) z.snd)

theorem read_col {l : X → Layout} {a : X → PriceIndex}
    (q : Fixed F l) (g : Fixed F a) : Reads F (fun x => colRate (l x) (a x)) := by
  have z := Fixed.var (F:=F) (X:=X × ℕ)
  exact fixed_axisSlope (z.fst.seq g) ((z.fst.seq q).snd.snd.snd.get z.snd)

theorem zero_reader (F X : Type) [Field F] [DecidableEq F] :
    Reads F (fun _ : X => fun _ => 0) :=
  Fixed.int 0

theorem first_program (F : Type) [Field F] [DecidableEq F] :
    ∃ (p : Code F One Streams) (C : ℕ), ∀ v,
      (p.run v).1 = firstPair v ∧ (p.run v).2 ≤ C*(v.1.1.1+v.1.1.2+1) := by
  let T := fun v : One => ((v.1.1.1+v.1.1.2+1:ℕ):ℝ)
  have h : Budget T := fun _ => Nat.one_le_cast.mpr (Nat.succ_pos _)
  have q := Fixed.var (F:=F) (X:=One)
  have a : Paid F id firstPair T :=
    (paid_dense h (q.fst.fst.snd.inc (.num 1)) (zero_reader F One) (read_row q.fst q.snd)
      (.bit true) (r:=id) (fun v => Nat.cast_le.mpr (by simp only [id];omega))).pair
    (paid_dense h q.fst.fst.fst (zero_reader F One) (read_col q.fst q.snd)
      (.bit false) (r:=id) (fun v => Nat.cast_le.mpr (by simp only [id];omega)))
  obtain ⟨p,C,b⟩ := a
  refine ⟨p,C,fun v => ⟨(b v).1,?_⟩⟩
  exact_mod_cast (show ((p.run v).2:ℝ) ≤ C*((v.1.1.1+v.1.1.2+1:ℕ):ℝ) from (b v).2)

theorem steady_program (F : Type) [Field F] [DecidableEq F] :
    Fixed F steadyPair := by
  have h : Budget (fun _ : One => (1:ℝ)) := fun _ => le_rfl
  have q := Fixed.var (F:=F) (X:=One)
  have a : Paid F id steadyPair (fun _ => 1) :=
    (paid_idle h (q.fst.fst.snd.inc (.num 1)) (read_row q.fst q.snd) (.bit true) (r:=id)).pair
    (paid_idle h q.fst.fst.fst (read_col q.fst q.snd) (.bit false) (r:=id))
  obtain ⟨p,C,b⟩ := a
  refine ⟨C,p,fun v => ⟨(b v).1,?_⟩⟩
  have z : ((p.run v).2:ℝ) ≤ C*1 := (b v).2
  rw [mul_one] at z
  exact Nat.cast_le.mp z

/-! Retrieving any candidate and testing whether it determines a genuine cut use constant arithmetic and memory operations. -/
section
variable {a b : X → PriceIndex} {l : X → Ids} {u : X → Proposal} {k : X → ℕ} {p : X → Change}

theorem fixed_which (h : Fixed F a) (g : Fixed F b) (z : Fixed F l) (j : Fixed F k) :
    Fixed F (fun x => which (a x) (b x) (l x) (k x)) := by
  have n := (Fixed.num 2).times z.fst
  exact (j.lt z.fst).by_test (z.snd.get j)
    ((j.lt n).by_test (fixed_alternative h.fst (z.snd.get (j.dec z.fst)))
      (fixed_alternative g.fst (z.snd.get (j.dec n))))

theorem fixed_trial (h : Fixed F p) (z : Fixed F l) (j : Fixed F k) :
    Fixed F (fun x => trial (p x) (l x) (k x)) :=
  h.fst.snd.snd.fst.get (fixed_which h.snd.fst h.snd.snd.fst z j)

theorem fixed_twice (h : Fixed F p) (z : Fixed F l) (j : Fixed F k) :
    Fixed F (fun x => twice (p x) (l x) (k x)) := by
  have n := (Fixed.num 3).times z.fst
  exact (j.lt n).by_test (fixed_trial h z j) ((fixed_trial h z (j.dec n)).inc (.num 1))

theorem fixed_count (q : Fixed F u) : Fixed F (fun x => count (u x)) :=
  (fixed_span q.fst).inc ((Fixed.num 6).times q.snd.snd.fst)

theorem fixed_target (q : Fixed F u) (j : Fixed F k) :
    Fixed F (fun x => target (u x) (k x)) := by
  have t := fixed_span q.fst
  exact (j.lt t).by_test (q.snd.fst.get j) (fixed_twice q.fst q.snd.snd (j.dec t))

def accept (z : Proposal) (k : ℕ) :=
  proposed z.1.1.1.1 (oldCol z.1) (newCol z.1) (target z k)

theorem fixed_accept (q : Fixed F u) (j : Fixed F k) :
    Fixed F (fun x => accept (u x) (k x)) := by
  have h := Fixed.var (F:=F) (X:=Change)
  exact fixed_proposed q.fst (fixed_target q j) h.fst.fst.fst
    (read_col h.fst h.snd.fst) (read_col h.fst h.snd.snd.fst)

theorem Valid.accepted {p : Change} (v : Valid p) (i : ℕ) :
    i ∈ commandsAt p ↔ ∃ k < count (source p),
      accept (source p) k = true ∧ target (source p) k = i := by
  have q (k) : accept (source p) k = true ↔ target (source p) k ∈ commandsAt p :=
    proposed_iff _ _ _ _
  constructor
  · intro e
    obtain ⟨k,u,t⟩ := v.covers e
    exact ⟨k,u,(q k).mpr (t.symm ▸ e),t⟩
  rintro ⟨k,u,e,rfl⟩
  exact (q k).mp e

end

/-! Sort and deduplicate exactly those proposals that implement a change of rate, an isolated active command or the initial address. -/
theorem paid_source (p : I → Change) (h : Budget T)
    (m : ∀ i, ((p i).1.1.2:ℝ) ≤ T i)
    (k : ∀ i, ((p i).2.2.2.1:ℝ) ≤ T i)
    (b : ∀ i, (span (p i):ℝ)*logFactor (p i).1.1.1 ≤ T i) :
    Paid F p (fun i => source (p i)) T := by
  have a := Paid.input (a:=p) (F:=F) (T:=T)
  have z := paid_prepare a h m
  have y := paid_stamps a.snd.fst.fst.fst a.snd.snd.fst.fst.fst a.snd.snd.snd h k
  exact a.pair ((z.seq (paid_edges (fun i => prepare (p i)) h b)).pair y.fst)

theorem paid_candidates (p : I → Change) (v : ∀ i, Valid (p i)) (h : Budget T)
    (q : Paid F p (fun i => source (p i)) T)
    (b : ∀ i, (SparseKeys.sortCost (p i).1.1.1 (count (source (p i))):ℝ) ≤ T i) :
    Paid F p (fun i => addresses (commandsAt (p i))) T := by
  have a := Fixed.var (F:=F) (X:=Proposal)
  have z := Fixed.var (F:=F) (X:=Proposal × ℕ)
  apply q.seq
  exact Select.sparse (fixed_count a) a.fst.fst.fst.fst (fixed_target z.fst z.snd)
    (fixed_accept z.fst z.snd) h b
    (fun i j e => mem_range.mp (mem_filter.mp e).1) (fun i j => (v i).accepted j)

theorem paid_columns (p : I → Change) (v : ∀ i, Valid (p i)) (h : Budget T)
    (q : Paid F p (fun i => source (p i)) T)
    (b : ∀ i, (SparseKeys.sortCost (p i).1.1.1 (count (source (p i))):ℝ) ≤ T i) :
    Paid F p (fun i => Select.commands (p i).1.1.1 false (oldCol (p i)) (newCol (p i))) T := by
  have x := Fixed.var (F:=F) (X:=Change)
  refine paid_orders h x.fst.fst.fst (read_col x.fst x.snd.fst) (read_col x.fst x.snd.snd.fst)
    (.bit false) (paid_candidates p v h q b) ?_
  intro i
  exact (Nat.cast_le.mpr (((v i).amount.trans (Nat.le_add_right _ 2)).trans
    (SparseKeys.cost_min _ _))).trans (b i)

/-! The sorting cost is proportional to the number of edited axes plus the row count, with one logarithmic factor. There is no column count term. -/
def stepTime (p : Change) := (p.1.1.2+p.2.2.2.1+1)*logFactor p.1.1.1

theorem step_floor (p : Change) : p.1.1.2+p.2.2.2.1+1 ≤ stepTime p :=
  Nat.le_mul_of_pos_right _ (logFactor_pos _)

theorem count_le (p : Change) :
    count (source p) + 2 ≤ 18*(p.1.1.2+p.2.2.2.1+1) := by
  change 8*p.1.1.2+3 + 6*(stamps p.2.1.1.1 p.2.2.1.1.1 p.2.2.2).1.1 + 2 ≤ _
  have := stamps_le p.2.1.1.1 p.2.2.1.1.1 p.2.2.2
  omega

theorem sort_le (p : Change) :
    SparseKeys.sortCost p.1.1.1 (count (source p)) ≤ 36*stepTime p := by
  calc
    _ ≤ (2*logFactor p.1.1.1)*(18*(p.1.1.2+p.2.2.2.1+1)) :=
      Nat.mul_le_mul (by unfold SparseKeys.depth;have := logFactor_pos p.1.1.1;omega) (count_le p)
    _ = 36*stepTime p := by unfold stepTime;ring

theorem edge_le (p : Change) : span p*logFactor p.1.1.1 ≤ 36*stepTime p := by
  unfold stepTime span
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (by omega)

theorem paid_change (p : I → Change) (v : ∀ i, Valid (p i)) :
    Paid F p (fun i => changedPair (p i)) (fun i => ((36*stepTime (p i):ℕ):ℝ)) := by
  let T := fun i => ((36*stepTime (p i):ℕ):ℝ)
  have c (i) := step_floor (p i)
  have h : Budget T := fun i => Nat.one_le_cast.mpr (by have := c i;omega)
  have x := Fixed.var (F:=F) (X:=Change)
  have u : Paid F p (fun i => source (p i)) T :=
    paid_source p h (fun i => Nat.cast_le.mpr (by have := c i;omega))
      (fun i => Nat.cast_le.mpr (by have := c i;omega))
      (fun i => by rw [← Nat.cast_mul];exact Nat.cast_le.mpr (edge_le _))
  exact (paid_dense h (x.fst.fst.snd.inc (.num 1))
    (read_row x.fst x.snd.fst) (read_row x.fst x.snd.snd.fst) (.bit true)
    (fun i => Nat.cast_le.mpr (by have := c i;omega))).pair
    (paid_columns p v h u (fun i => Nat.cast_le.mpr (sort_le _)))

theorem change_program (F : Type) [Field F] [DecidableEq F] :
    ∃ (q : Code F Change Streams) (C : ℕ), ∀ p, Valid p →
      (q.run p).1 = changedPair p ∧ (q.run p).2 ≤ C*stepTime p := by
  let P := {p : Change // Valid p}
  obtain ⟨q,C,g⟩ := paid_change (F:=F) (fun p : P => p.val) (fun p => p.property)
  refine ⟨q,C*36,fun p v => ⟨(g ⟨p,v⟩).1,?_⟩⟩
  rw [Nat.mul_assoc]
  apply Nat.cast_le (α:=ℝ) |>.mp
  rw [Nat.cast_mul]
  exact (g ⟨p,v⟩).2

/-! Compute the common layout directly from the launch, including the depth scan and all prefix comparisons. -/
def arrange (a : Track F) := layoutFor a.start a.wide a.depthLimit

def startCost (a : Track F) :=
  a.wide+1+BranchOrder.buildTime (BranchOrder.chart a.wide a.start) a.depthLimit

theorem paid_layout (A : I → Track F) :
    Paid F (fun i => (A i).launch) (fun i => arrange (A i)) (fun i => (startCost (A i):ℝ)) := by
  let T := fun i => (startCost (A i):ℝ)
  let x := fun i => (A i).startInput (A i).depthLimit
  have h : Budget T := fun i => Nat.one_le_cast.mpr (by unfold startCost;omega)
  have q : Paid F (fun i => (A i).launch) x T :=
    (depth_paid A).mono fun i => Nat.cast_le.mpr (Nat.le_add_right _ _)
  have y := Fixed.var (F:=F) (X:=StartPort F)
  have b := y.fst.snd.fst
  have u := (y.fst.fst.snd.fst.pair b.fst.fst.fst.fst.fst.snd).paid x h
  have r := BranchOrder.paid_order (F:=F)
    (fun i => BranchOrder.chart (A i).wide (thin (A i).start)) (fun i => (A i).depthLimit)
    (fun i => (A i).depth_prepared) (T:=T)
    (fun i => Nat.cast_le.mpr (Nat.le_add_left _ ((A i).wide+1)))
  have s := u.pair (b.fst.fst.fst.fst.snd.fst.pair b.snd |>.paid x h)
  exact q.seq (u.pair ((s.pair (y.snd.paid x h)).seq r))

theorem setup_program (F : Type) [Field F] [DecidableEq F] :
    ∃ (q : Code F (Launch F) Layout) (C : ℕ), ∀ a : Track F,
      (q.run a.launch).1 = arrange a ∧ (q.run a.launch).2 ≤ C*startCost a := by
  obtain ⟨q,C,b⟩ := paid_layout (@id (Track F))
  refine ⟨q,C,fun a => ⟨(b a).1,?_⟩⟩
  apply Nat.cast_le (α:=ℝ) |>.mp
  rw [Nat.cast_mul]
  exact (b a).2

/-! One fixed family of routines handles the layout, both dense initial scans, changed rates and idle steps. -/
structure Program (F : Type) [Field F] [DecidableEq F] where
  setup : Code F (Launch F) Layout
  first : Code F One Streams
  steady : Code F One Streams
  step : Code F Change Streams
  C : ℕ
  pos : 0 < C
  setup_ok : ∀ a : Track F, (setup.run a.launch).1 = arrange a ∧
    (setup.run a.launch).2 ≤ C*startCost a
  first_ok : ∀ v, (first.run v).1 = firstPair v ∧ (first.run v).2 ≤ C*(v.1.1.1+v.1.1.2+1)
  steady_ok : ∀ v, (steady.run v).1 = steadyPair v ∧ (steady.run v).2 ≤ C
  step_ok : ∀ p, Valid p → (step.run p).1 = changedPair p ∧ (step.run p).2 ≤ C*stepTime p

theorem program_exists (F : Type) [Field F] [DecidableEq F] : Nonempty (Program F) := by
  obtain ⟨a,A,g⟩ := setup_program F
  obtain ⟨b,B,h⟩ := first_program F
  obtain ⟨C,c,i⟩ := steady_program F
  obtain ⟨d,D,j⟩ := change_program F
  let M := A+B+C+D+1
  refine ⟨⟨a,b,c,d,M,Nat.succ_pos _,?_,?_,?_,?_⟩⟩
  · exact fun x => ⟨(g x).1,(g x).2.trans (Nat.mul_le_mul_right _ (by unfold M;omega))⟩
  · exact fun x => ⟨(h x).1,(h x).2.trans (Nat.mul_le_mul_right _ (by unfold M;omega))⟩
  · exact fun x => ⟨(i x).1,(i x).2.trans (by change C ≤ M;unfold M;omega)⟩
  exact fun x v => ⟨(j x v).1,(j x v).2.trans (Nat.mul_le_mul_right _ (by unfold M;omega))⟩

/-! Connect the two streams to the exact input consumed by the existing segmented relay updater and by the event driver. -/
section
variable {a : Track F}

def movesAt (a : Track F) (j : ℕ) : Streams :=
  let f := a.previous a.depthLimit j
  let g := a.tuned a.depthLimit j
  (Alarm.Segments.stream (dial a.start) true (f true) (g true),
    Alarm.Segments.stream (dial a.start) false (f false) (g false))

theorem moves_eq (h : a.Sound) (j : ℕ) :
    movesAt a j =
      (Select.commands (a.top+1) true (a.previous a.depthLimit j true) (a.tuned a.depthLimit j true),
       Select.commands a.wide false (a.previous a.depthLimit j false) (a.tuned a.depthLimit j false)) := by
  simp only [movesAt,Alarm.Segments.stream,Select.commands,dial_count h]
  rfl

def toClock (v : Alarm.Relay.Book × Held.Frame F × Streams) : Alarm.Segments.Batch F :=
  (((v.1,v.2.2.1),v.2.1),v.2.2.2)

theorem clock_input {key : Alarm.Relay.Book} (u : key.1 = dial a.start) (j : ℕ) :
    toClock (key,a.during j,movesAt a j) = a.tuneInput a.depthLimit j key := by
  simp only [toClock,movesAt,tuneInput,Alarm.Segments.input,Alarm.Segments.entry,u]

end

/-! Only indices in the live ranges enter the stream. The layout and the two active-group indices give the same lists as the mathematical trajectories. -/
section
variable {a : Track F} {D₀ : Family F (Fin a.wide) U}
    {R₀ : Hubs D₀ H} {P₀ : H → FamilyOut F (Fin a.wide)} {w₀ : Look R₀ x P₀}
    {v₀ : Look w₀.peel.hubs (hopBack x) w₀.peel.parts}

theorem first_agrees (h : a.Sound) (u : x = a.start)
    (f : CountsFor w₀ A) : firstPair (arrange a,A) = movesAt a 0 := by
  subst x
  rw [moves_eq h]
  refine Prod.ext (Select.commands_congr true (fun _ _ => rfl) ?_)
    (Select.commands_congr false (fun _ _ => rfl) ?_)
  · exact row_eq f (old:=a.start) (d:=a.depthLimit) rfl
  exact col_eq f a.depth_prepared

theorem step_agrees (h : a.Sound) (u : x = a.states j) (l : Ids)
    (f : CountsFor w₀ A) (g : CountsFor v₀ B) :
    changedPair (arrange a,A,B,l) = movesAt a (j+1) := by
  subst x
  have q : (hopBack (a.states j)).1.1.1.1.1.2 = a.start.1.1.1.1.1.2 := h.top_at j
  rw [moves_eq h]
  simp only [tuned,state_next]
  exact Prod.ext (Select.commands_congr true
    (row_eq f (old:=a.start) (d:=a.depthLimit) (h.top_at j))
    (row_eq g (old:=a.start) (d:=a.depthLimit) q))
    (Select.commands_congr false (col_eq f a.depth_prepared) (col_eq g a.depth_prepared))

theorem steady_agrees (h : a.Sound) (u : x = a.states j)
    (f : CountsFor w₀ A) (g : CountsFor v₀ A) :
    steadyPair (arrange a,A) = movesAt a (j+1) :=
  step_agrees h u (0,fun _ => 0) f g

end

/-! Launch, initialization, sparse transition and idle-step specifications for the same physical program. -/
section
variable {a : Track F} {D₀ : Family F (Fin a.wide) U}
    {R₀ : Hubs D₀ H} {P₀ : H → FamilyOut F (Fin a.wide)} {w₀ : Look R₀ x P₀}
    {v₀ : Look w₀.peel.hubs (hopBack x) w₀.peel.parts}
    {l : Ids} {N : ℕ}

theorem opening_le (h : a.Sound) (c : a.cols ≤ N) (g : Cruise.initialMass a ≤ 10*N) :
    startCost a + (a.wide + a.top + 1) ≤ 40*(a.high*N*logFactor N) := by
  have u := h.fit.cols.trans c
  have t : a.top+1 ≤ a.high := by have := h.fit.rows;omega
  have y := (Track.depth_bound h).trans g
  have q := logFactor_scale (show a.depthLimit+1 ≤ 11*N by omega)
  have w : (a.wide+1)*((a.top+1)*logFactor (a.depthLimit+1)) ≤ 12*(a.high*N*logFactor N) :=
    (Nat.mul_le_mul u (Nat.mul_le_mul t q)).trans_eq (by ring)
  have z : N ≤ a.high*N*logFactor N :=
    (Nat.le_mul_of_pos_left _ (by omega)).trans (Nat.le_mul_of_pos_right _ (logFactor_pos _))
  have r : a.high ≤ a.high*N*logFactor N :=
    (Nat.le_mul_of_pos_right _ (by omega)).trans (Nat.le_mul_of_pos_right _ (logFactor_pos _))
  change a.wide+1+((a.wide+1)*((a.top+1)*logFactor (a.depthLimit+1))+
    a.wide+(a.depthLimit+1+1)+(a.top+a.top+1))+(a.wide+a.top+1) ≤ _
  omega

namespace Program
variable (p : Program F)
include p

theorem initialized (h : a.Sound) (u : x = a.start) (f : CountsFor w₀ A) :
    (p.first.run (arrange a,A)).1 = movesAt a 0 ∧
    (p.first.run (arrange a,A)).2 ≤ p.C*(a.wide+a.top+1) :=
  ⟨(p.first_ok _).1.trans (first_agrees h u f),(p.first_ok _).2⟩

theorem launched (h : a.Sound) (c : a.cols ≤ N) (g : Cruise.initialMass a ≤ 10*N)
    (u : x = a.start) (f : CountsFor w₀ A) :
    (p.setup.run a.launch).1 = arrange a ∧
    (p.first.run (arrange a,A)).1 = movesAt a 0 ∧
    (p.setup.run a.launch).2 + (p.first.run (arrange a,A)).2 ≤
      (p.C*40)*(a.high*N*logFactor N) := by
  have r := p.initialized h u f
  refine ⟨(p.setup_ok _).1,r.1,?_⟩
  rw [Nat.mul_assoc]
  exact (Nat.add_le_add (p.setup_ok _).2 r.2).trans
    ((Nat.mul_add _ _ _).symm.le.trans (Nat.mul_le_mul_left _ (opening_le h c g)))

theorem moved (h : a.Sound) (u : x = a.states j)
    (o : Bands.Ordered a.wide x) (z : w₀.Static a.start) (t : Transition w₀ v₀ A B l) :
    (p.step.run (arrange a,A,B,l)).1 = movesAt a (j+1) ∧
    (p.step.run (arrange a,A,B,l)).2 ≤ p.C*((a.top+l.1+1)*logFactor a.wide) := by
  have q : x.1.1.1.1.1.2 = a.start.1.1.1.1.1.2 := by rw [u];exact h.top_at j
  have c := t.valid o q h.order (q ▸ w₀.state.root.data.bound) z a.depth_prepared
  exact ⟨(p.step_ok _ c).1.trans (step_agrees h u l t.prior t.later),(p.step_ok _ c).2⟩

theorem retained (h : a.Sound) (u : x = a.states j)
    (f : CountsFor w₀ A) (g : CountsFor v₀ A) :
    (p.steady.run (arrange a,A)).1 = movesAt a (j+1) ∧
    (p.steady.run (arrange a,A)).2 ≤ p.C :=
  ⟨(p.steady_ok _).1.trans (steady_agrees h u f g),(p.steady_ok _).2⟩

end Program

end

end NR53.Front.Look.ScanEnv.Initial.Rates
