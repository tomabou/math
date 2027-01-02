import NR53.WagtailTree
import NR53.ThrushHold
import NR53.DoveResult
import NR53.BundleMetaTables
import NR53.PloverStart
import NR53.OspreyDesk
import NR53.SkylarkFixed

/-! The two order statistics read only the initial guide and its initial parents. The second chart of Fields can be filled by a projection of that same guide. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look.ScanEnv.Initial
open Finset Reserve Alarm OrderTree Reserve.Splice Reserve.Bundle Reserve.Head
open Skew Skew.Hubs Wedge Skew.Hubs.Delayed Scope
open Stages Phys Phys.Bands Activity Pilot
open Skew.Hubs.EndTime Wedge.Ladder Reserve.Recall Skew.Hubs.Guide Classical
open Phys.Uncut Phys.Reader.Collect Reserve.Borders Reserve.Strand
variable {F X : Type} [Field F] [DecidableEq F] {n m d k i j J l t dim : ℕ}
  {U H : Type} [Fintype U]
  {D : Family F (Fin n) U} {R : Hubs D H} {x : Cabinet F} {P : H → FamilyOut F (Fin n)}
  {w : Look R x P} {ρ : Fin n → ℕ} {S : Finset ℕ}
  {z : Carried F} {base : Mem ℕ} {g : Log.Book} {b : Mem ℕ × Mem ℕ}
  {u : Layers} {o : Bins}
open Front.Pulse.Journal Reserve.ByKey
variable {σ : Stream.Stamp} {ds : List Alarm.Record} {alerts : Mem (Alert F)}

abbrev Tips := Mem ℕ × Mem ℕ

def tipArgs (z : Carried F) (base : Mem ℕ) : Fields F :=
  ((z.1,z.1.1.1),base,z.2.2,z.2.1.2.2.1)

def tipPair (v : Fields F) : Tips := (headsOf v, pinsOf v)

theorem tip_valid (h : w.Initialized ρ base z) :
    let p := tipPair (tipArgs (priorState z) base)
    w.HeadsAt ρ p.1 ∧ w.PeakPins base z.2.2 p.2 := by
  simp only [tipPair,tipArgs,priorState,h.map]
  exact ⟨head_ok (base:=base) (old:=z.2.2) (β:=logFactor n) h.index,
    pin_ok (base:=base) (old:=z.2.2) (ranks:=z.2.1.2.2.1) (β:=logFactor n) w⟩

theorem active_read (h : Log.Loaded n J w.ranksIn w.dye ρ g S) : ActiveRead w g := by
  intro i
  rw [h.showRank.member_iff]
  simp [ranksIn]

theorem along_first (w : Look R x P) (a : Ordered n x)
    (h : mass n (Phys.Roll.layer x) ≤ d) : Along w x d :=
  ⟨a,a,w.static_begin,rfl,w.state.root.data.bound,entry_height w a h⟩

/-! Two winner tables, with one comparison score and one key per inspected axis. -/
theorem tip_pair_program (F : Type) [Field F] [DecidableEq F] :
    ∃ (p : Code F (Fields F) Tips) (C : ℕ), ∀ z,
      (p.run z).1 = tipPair z ∧ (p.run z).2 ≤ C*(sizeOfData z+1) := by
  let T := fun b : Fields F => (sizeOfData b : ℝ)+1
  have h : Budget T := fun b => by simp [T]
  have e : ∀ b : Fields F, (sizeOfData b : ℝ) ≤ T b := fun _ => by simp [T]
  have f := Fixed.var (F:=F) (X:=Fields F × ℕ)
  have r := paid_winners fixed_size fixed_group fixed_move fixed_earlier
    (f.snd.inc (.num 1)) id h e
  have p := paid_winners fixed_size fixed_group fixed_saved fixed_weight f.snd id h e
  obtain ⟨q,C,u⟩ := r.pair p
  refine ⟨q,C,fun z => ⟨(u z).1,?_⟩⟩
  exact_mod_cast (show ((q.run z).2:ℝ) ≤ C*((sizeOfData z:ℝ)+1) from (u z).2)

def tipInput (F : Type) : Code F (Carried F × Mem ℕ) (Fields F) :=
  .pair (.pair (.seq .fst .fst) (.seq .fst (.seq .fst (.seq .fst .fst))))
    (.pair .snd (.pair (.seq .fst (.seq .snd .snd))
      (.seq .fst (.seq .snd (.seq .fst (.seq .snd (.seq .snd .fst)))))))

theorem tip_run (z : Carried F) (base : Mem ℕ) :
    (tipInput F).run (z,base) = (tipArgs z base,0) := by
  simp only [tipInput,Code.run,zero_add]
  rfl

/-! All inductive fields of the state at time zero. The physical handle for the initial order has room for every future transition. -/
def assemble (x : Cabinet F) (n : ℕ) (book : Log.Book) (tips : Tips)
    (u : Layers) (o : Bins) (parents : Mem ℕ) : Continuation F :=
  ((book,tips.1),(u,o),seedState (n,parents,tips.2),
    x.1.1.1.1.2.1,setClock x.1.1.1.2,startPanel F n (u.1,book))

theorem assembled (h : w.Initialized ρ base z)
    (r : Log.Loaded n (scanHeight n k) w.ranksIn w.dye ρ g S)
    (a : Regime w u) (f : Companions n u.1.1 o) :
    let tips := tipPair (tipArgs (priorState z) base)
    let v := assemble (thin x) n g tips u o z.2.2
    Carries w (scanHeight n k) base ρ S v ∧ slotSafe (scanHeight n k) k n v := by
  obtain ⟨e,l⟩ := tip_valid h
  refine ⟨⟨h.rank,h.time,h.inj,⟨_,h.index⟩,r.showRank,e,a,f,?_,rfl,
    first_quote (u.1,g) x n,panel_initial w (u.1,g)⟩,height_fits r.used k⟩
  exact seed_peaks h.rank h.memo l a.1.key

/-! Insert the primary labels and the parent handles. The price clock uses the initial per-axis constants from the saved physical state. -/
abbrev FinishIn (F : Type) := ℕ × Cabinet F × Log.Book × Tips × FirstData × Mem ℕ

def finish (v : FinishIn F) : Continuation F :=
  assemble v.2.1 v.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2.1.1 v.2.2.2.2.1.2 v.2.2.2.2.2

def finishCode (q : Code F SeedInfo SavedState) (a : Code F (Mem ℤ) PriceClock)
    (p : Code F (ℕ × PriceIndex) (GroupPanel F)) :
    Code F (FinishIn F) (Continuation F) :=
  let v : Code F (FinishIn F) (FinishIn F) := .id
  let n := v.seq .fst
  let x := v.seq (.seq .snd .fst)
  let g := v.seq (.seq .snd (.seq .snd .fst))
  let tips := v.seq (.seq .snd (.seq .snd (.seq .snd .fst)))
  let tail := v.seq (.seq .snd (.seq .snd (.seq .snd .snd)))
  let f := tail.seq .fst
  let saved := (.pair n (.pair (tail.seq .snd) (tips.seq .snd)) : Code F _ SeedInfo).seq q
  let keys := x.seq (.seq .fst (.seq .fst (.seq .fst (.seq .fst (.seq .snd .fst)))))
  let price := x.seq (.seq .fst (.seq .fst (.seq .fst (.seq .snd a))))
  let panel := (.pair n (.pair (f.seq (.seq .fst .fst)) g) : Code F _ (ℕ × PriceIndex)).seq p
  .pair (.pair g (tips.seq .fst))
    (.pair f (.pair saved (.pair keys (.pair price panel))))

theorem finish_run (q : Code F SeedInfo SavedState) (a : Code F (Mem ℤ) PriceClock)
    (p : Code F (ℕ × PriceIndex) (GroupPanel F)) (x : Cabinet F) (n : ℕ)
    (g : Log.Book) (b : Tips) (j : FirstData) (t : Mem ℕ) :
    let s := q.run (n,t,b.2)
    let r := a.run x.1.1.1.2
    let u := p.run (n,j.1.1,g)
    (finishCode q a p).run (n,x,g,b,j,t) =
      (((g,b.1), j, s.1,x.1.1.1.1.2.1,r.1,u.1), s.2+(r.2+u.2)) := by
  simp only [finishCode,Code.run,zero_add]

/-! The copies of the parent and panel tables have total linear cost, including the empty case. -/
theorem finish_program (F : Type) [Field F] [DecidableEq F] :
    ∃ (p : Code F (FinishIn F) (Continuation F)) (C : ℕ), ∀ v,
      (p.run v).1 = finish v ∧ (p.run v).2 ≤ C*(v.1+2) := by
  obtain ⟨q,C,h⟩ := seed_state_program F
  obtain ⟨D,a,e⟩ := fixed_setClock (Fixed.var (F:=F) (X:=Mem ℤ))
  obtain ⟨p,E,r⟩ := start_panel_program F
  refine ⟨finishCode q a p,C+(D+E),?_⟩
  rintro ⟨n,x,g,b,⟨u,o⟩,t⟩
  simp only [finish_run,finish,assemble,(h _).1,(e _).1,(r _ _).1,true_and]
  rw [Nat.add_mul,Nat.add_mul]
  exact Nat.add_le_add (h _).2 (Nat.add_le_add
    ((e _).2.trans (Nat.le_mul_of_pos_right _ (by omega)))
    ((r _ _).2.trans (Nat.mul_le_mul_left _ (Nat.le_succ _))))

/-! The first packet still holds the initial clock and representative count. The sorting routine receives only the number of steps and the initial carried state. -/
abbrev Start (F : Type) := (ℕ × ℕ × ℕ × ℕ) × Mem ℕ × Cabinet F × Stream.Stamp
abbrev Source (F : Type) := Start F × Carried F
abbrev Ready (F : Type) := Source F × (ℕ × Log.Book) × Tips

def setupAt (x : Cabinet F) (n k d dim : ℕ) (base : Mem ℕ) (σ : Stream.Stamp) : Start F :=
  ((n,k,d,dim),base,thin x,σ)

def layout (a : Code F (ℕ × ℕ) ℕ) (p : Code F (ℕ × Carried F) Log.Book)
    (q : Code F (Fields F) Tips) : Code F (Source F) (Ready F) :=
  let v : Code F (Source F) (Source F) := .id
  let n := v.seq (.seq .fst (.seq .fst .fst))
  let k := v.seq (.seq .fst (.seq .fst (.seq .snd .fst)))
  let base := v.seq (.seq .fst (.seq .snd .fst))
  .pair .id (.pair (.pair ((n.pair k).seq a) ((k.pair .snd).seq p))
    (((.snd : Code F (Source F) (Carried F)).pair base).seq ((tipInput F).seq q)))

theorem layout_run (a : Code F (ℕ × ℕ) ℕ) (p : Code F (ℕ × Carried F) Log.Book)
    (q : Code F (Fields F) Tips) (v : Source F) :
    let r := v.1
    let h := a.run (r.1.1,r.1.2.1)
    let f := p.run (r.1.2.1,v.2)
    let b := q.run (tipArgs v.2 r.2.1)
    (layout a p q).run v = ((v,(h.1,f.1),b.1),h.2+f.2+b.2) := by
  simp only [layout,Code.run,tip_run,zero_add]

/-! The calculated height is reused in the plan. The whole bill includes both the height computation and the independent construction of the tree. -/
theorem size_price (n k : ℕ) : n+2 ≤ nameTimeCost n k :=
  Nat.le_mul_of_pos_right _ (pow_pos (logFactor_pos _) _)

theorem logarithm_price (n k : ℕ) : logFactor (n+k) ≤ nameTimeCost n k :=
  (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans (Nat.le_mul_of_pos_left _ (by omega))

theorem layout_program (F : Type) [Field F] [DecidableEq F] :
    ∃ (a : Code F (Source F) (Ready F)) (C : ℕ),
      ∀ {n : ℕ} {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
      {x : Cabinet F} {P : H → FamilyOut F (Fin n)} {w : Look R x P}
      {ρ base z}, w.Initialized ρ base z → ∀ k d dim σ,
      let i := (setupAt x n k d dim base σ,priorState z)
      let r := a.run i
      (∃ g S, Log.Loaded n (scanHeight n k) w.ranksIn w.dye ρ g S ∧
        r.1 = (i,(scanHeight n k,g),tipPair (tipArgs (priorState z) base))) ∧
      r.2 ≤ C*nameTimeCost n k := by
  obtain ⟨a,A,u⟩ := height_code F
  obtain ⟨p,C,v⟩ := tree_at_height F
  obtain ⟨q,B,l⟩ := tip_pair_program F
  refine ⟨layout a p q,A+C+B,?_⟩
  intro n U H _ D R x P w ρ base z h k d dim σ
  obtain ⟨⟨S,b⟩,f⟩ := v h k
  have r : sizeOfData (tipArgs (priorState z) base) = n := seed_size h
  have e := (l (tipArgs (priorState z) base)).2
  rw [r] at e
  simp only [layout_run,setupAt,(u _ _).1,(l _).1]
  refine ⟨⟨_,S,b,rfl⟩,?_⟩
  rw [Nat.add_mul,Nat.add_mul]
  exact Nat.add_le_add (Nat.add_le_add ((u _ _).2.trans
    (Nat.mul_le_mul_left _ (logarithm_price n k))) f)
      (e.trans (Nat.mul_le_mul_left _ ((Nat.le_succ _).trans (size_price n k))))

/-! The directory, bucket tables and labels of an initial state are passed to the assembly in one shared record. -/
abbrev TablesIn (F : Type) := Ready F × EntryTables
abbrev FirstPlan (F : Type) := ScanPlan × Continuation F

def entryArgs (v : Ready F) : EntryInfo F :=
  let u := v.1.1
  (u.2.2.1, u.1.2.2.1, u.2.2.2, v.2.1.2)

def finishArgs (v : TablesIn F) : ScanPlan × FinishIn F :=
  let a := v.1.1.1
  let z := v.1.1.2
  let r := v.1.2
  (((a.1.1,z.1.2.1),(r.1.1,z.1.2.2.2,a.1.2.2.2),a.2.1,v.2.1),
    a.1.1,a.2.2.1,r.1.2,r.2,v.2.2,z.2.2)

theorem fixed_entryArgs (F : Type) [Field F] [DecidableEq F] : Fixed F (entryArgs (F:=F)) := by
  have q := Fixed.var (F:=F) (X:=Ready F)
  have a := q.fst.fst
  exact a.snd.snd.fst.pair (a.fst.snd.snd.fst.pair
    (a.snd.snd.snd.pair q.snd.fst.snd))

theorem fixed_finishArgs (F : Type) [Field F] [DecidableEq F] :
    Fixed F (finishArgs (F:=F)) := by
  have q := Fixed.var (F:=F) (X:=TablesIn F)
  have a := q.fst.fst.fst
  have z := q.fst.fst.snd
  have r := q.fst.snd
  have x := a.fst.fst.pair z.fst.snd.fst
  have y := r.fst.fst.pair (z.fst.snd.snd.snd.pair a.fst.snd.snd.snd)
  have p := x.pair (y.pair (a.snd.fst.pair q.snd.fst))
  exact p.pair (a.fst.fst.pair (a.snd.snd.fst.pair (r.fst.snd.pair (r.snd.pair
    (q.snd.snd.pair z.snd.snd)))))

/-! Separate the two charged programs from their projections; the branch search table is evaluated once. -/
def connect (a : Code F (Ready F) (EntryInfo F))
    (p : Code F (EntryInfo F) EntryTables)
    (b : Code F (TablesIn F) (ScanPlan × FinishIn F))
    (q : Code F (FinishIn F) (Continuation F)) : Code F (Ready F) (FirstPlan F) :=
  .seq (.pair .id (a.seq p)) (b.seq (.pair .fst (.seq .snd q)))

theorem connect_run {a : Code F (Ready F) (EntryInfo F)}
    (p : Code F (EntryInfo F) EntryTables)
    {b : Code F (TablesIn F) (ScanPlan × FinishIn F)}
    (q : Code F (FinishIn F) (Continuation F)) (i : Ready F)
    (h : (a.run i).1 = entryArgs i) (l : ∀ z, (b.run z).1 = finishArgs z) :
    let y := p.run (entryArgs i)
    let args := finishArgs (i,y.1)
    let r := q.run args.2
    (connect a p b q).run i =
      ((args.1,r.1),(a.run i).2 + y.2 + ((b.run (i,y.1)).2 + r.2)) := by
  simp only [connect,Code.run,h,l,zero_add]

def afterSetup (x : Cabinet F) (n k d dim : ℕ) (base : Mem ℕ) (σ : Stream.Stamp)
    (z : Carried F) (g : Log.Book) : Ready F :=
  ((setupAt x n k d dim base σ,priorState z),
    (scanHeight n k,g),tipPair (tipArgs (priorState z) base))

theorem finish_args (h : w.Initialized ρ base z)
    (k d dim : ℕ) (σ : Stream.Stamp) (g : Log.Book) (u : EntryTables)
    (e : u.1 = Borders.directory (BranchOrder.chart n x) d) :
    finishArgs (afterSetup x n k d dim base σ z g,u) =
      (scheme n (scanHeight n k) dim x d base,
        n, thin x, g, tipPair (tipArgs (priorState z) base), u.2,z.2.2) := by
  simp only [finishArgs,afterSetup,setupAt,priorState,h.map,e]
  rfl

/-! The initialization contract retains the actual live tree of the first state. This also fixes the prepaid potential needed in the amortized scan bound. -/
def BuiltAt (w : Look R x P) (k d dim : ℕ) (base : Mem ℕ)
    (ρ : Fin n → ℕ) (q : FirstPlan F) : Prop :=
  let J := scanHeight n k
  q.1 = scheme n J dim x d base ∧
    ∃ S, Carries w J base ρ S q.2 ∧ slotSafe J k n q.2 ∧ prepay J S ≤ Log.fillCost n J

def setupCost (x : Cabinet F) (n k d : ℕ) :=
  nameTimeCost n k + BranchOrder.buildTime (BranchOrder.chart n x) d

theorem finish_valid (h : w.Initialized ρ base z)
    (r : Log.Loaded n (scanHeight n k) w.ranksIn w.dye ρ g S)
    (d dim : ℕ) (σ : Stream.Stamp) (t : EntryTables)
    (e : t.1 = Borders.directory (BranchOrder.chart n x) d)
    (a : Regime w t.2.1) (f : Companions n t.2.1.1.1 t.2.2) :
    let v := finishArgs (afterSetup x n k d dim base σ z g,t)
    BuiltAt w k d dim base ρ (v.1,finish v.2) := by
  dsimp only
  rw [finish_args h _ _ _ _ _ _ e]
  obtain ⟨p,q⟩ := assembled h r a f
  exact ⟨rfl,S,p,q,r.paid⟩

theorem setup_bound (x : Cabinet F) (n k d : ℕ) :
    1 ≤ setupCost x n k d ∧ n+2 ≤ setupCost x n k d ∧
      BranchOrder.buildTime (BranchOrder.chart n x) d ≤ setupCost x n k d := by
  have := size_price n k
  unfold setupCost
  omega

/-! One program constructs the search directory, initial labels and stored parent data from a loaded tree and the initial physical state. -/
set_option maxHeartbeats 1250000 in
theorem connect_program (F : Type) [Field F] [DecidableEq F] :
    ∃ (a : Code F (Ready F) (FirstPlan F)) (C : ℕ),
      ∀ {n : ℕ} {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
      {x : Cabinet F} {P : H → FamilyOut F (Fin n)} {w : Look R x P}
      {ρ base z g S k d dim σ}, w.Initialized ρ base z →
      Log.Loaded n (scanHeight n k) w.ranksIn w.dye ρ g S →
      Ordered n x → mass n (Phys.Roll.layer x) ≤ d → Stream.Represents σ x →
      let r := a.run (afterSetup x n k d dim base σ z g)
      BuiltAt w k d dim base ρ r.1 ∧ r.2 ≤ C*setupCost x n k d := by
  obtain ⟨A,a,l⟩ := fixed_entryArgs F
  obtain ⟨p,C,r⟩ := initialize_tables F
  obtain ⟨B,b,t⟩ := fixed_finishArgs F
  obtain ⟨q,D₁,f⟩ := finish_program F
  refine ⟨connect a p b q,A+C+(B+D₁),?_⟩
  intro n U H _ D R x P w ρ base z g S k d dim σ e v o u m
  let i := afterSetup x n k d dim base σ z g
  let y := p.run (entryArgs i)
  let j := finishArgs (i,y.1)
  have p₀ : y.1.1 = Borders.directory (BranchOrder.chart n x) d ∧
      Regime w y.1.2.1 ∧ Companions n y.1.2.1.1.1 y.1.2.2 ∧
        y.2 ≤ C*BranchOrder.buildTime (BranchOrder.chart n x) d :=
    r w o u m (active_read v)
  obtain ⟨eq,a₀,b₀,h⟩ := p₀
  have q₀ : (q.run j.2).2 ≤ D₁*(n+2) := (f j.2).2
  obtain ⟨one,nn,cc⟩ := setup_bound x n k d
  change BuiltAt w k d dim base ρ ((connect a p b q).run i).1 ∧ _
  rw [connect_run p q i (l i).1 (fun v => (t v).1)]
  constructor
  · change BuiltAt w k d dim base ρ (j.1,(q.run j.2).1)
    rw [(f _).1]
    exact finish_valid e v d dim σ y.1 eq a₀ b₀
  · rw [Nat.add_mul,Nat.add_mul,Nat.add_mul]
    exact Nat.add_le_add (Nat.add_le_add ((l i).2.trans (Nat.le_mul_of_pos_right _ one))
      (h.trans (Nat.mul_le_mul_left _ cc)))
      (Nat.add_le_add ((t (i,y.1)).2.trans (Nat.le_mul_of_pos_right _ one))
        (q₀.trans (Nat.mul_le_mul_left _ nn)))

end NR53.Front.Look.ScanEnv.Initial
