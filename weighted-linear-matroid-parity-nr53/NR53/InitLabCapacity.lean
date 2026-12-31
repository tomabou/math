import NR53.InitLabReadyProgram
import NR53.UncutScreen
import NR53.LadderSeedState
import NR53.Magnitude
import NR53.TernSeries

/-! The earlier mathematical seed is needed only to state the invariant. The executable input retains its projected form. -/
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

section
variable {σ : Stream.Stamp} {ds : List Alarm.Record} {alerts : Mem (Alert F)}

set_option maxHeartbeats 1400000 in
theorem first_plan_program (F : Type) [Field F] [DecidableEq F] :
    ∃ (a : Code F (Source F) (FirstPlan F)) (C : ℕ),
      ∀ {n : ℕ} {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
      {x : Cabinet F} {P : H → FamilyOut F (Fin n)} {w : Look R x P}
      {ρ base z d σ}, w.Initialized ρ base z →
      Ordered n x → mass n (Phys.Roll.layer x) ≤ d → Stream.Represents σ x →
      ∀ k dim, let r := a.run (setupAt x n k d dim base σ,priorState z)
      BuiltAt w k d dim base ρ r.1 ∧ r.2 ≤ C*setupCost x n k d := by
  obtain ⟨a,C,l⟩ := layout_program F
  obtain ⟨q,E,f⟩ := connect_program F
  refine ⟨a.seq q,C+E,?_⟩
  intro n U H _ D R x P w ρ base z d σ h o u m k dim
  obtain ⟨⟨g,S,r,e⟩,t⟩ := l h k d dim σ
  obtain ⟨b,j⟩ := f (dim:=dim) h r o u m
  dsimp only [Code.run]
  rw [e,Nat.add_mul]
  exact ⟨b,Nat.add_le_add (t.trans (Nat.mul_le_mul_left _ (Nat.le_add_right ..))) j⟩

/-! Recover the initial stamp from the stored parent cards and the scalar parts of the physical cabinet. -/
abbrev ClockIn (F : Type) := Cabinet F × Carried F

def readClock (a : ClockIn F) : Stream.Stamp :=
  let x := a.1
  let u := a.2.1.1
  let n := u.1.1.1
  (u.1.1,(tab 0 n (pinAt u.1 u),tab 0 n (markAt u)),EchoCheck.tap u n,
    x.1.1.2.1,x.1.1.1.2,0)

theorem clock_ok (h : w.Initialized ρ base z) :
    Stream.Represents (readClock (thin x,priorState z)) x := by
  simp only [readClock,priorState,h.map]
  refine ⟨rfl,rfl,?_,rfl,?_,?_⟩
  · intro i e
    exact tab_in _ _ e
  · simp only [Stream.origin,Nat.cast_zero,sub_zero]
    rfl
  · intro i _
    simp only [Stream.price,Nat.cast_zero,zero_mul,add_zero]
    rfl

theorem paid_clock (F : Type) [Field F] [DecidableEq F] :
    Paid F id (readClock (F:=F)) (fun x => (x.2.1.1.1.1.1:ℝ)+1) := by
  let T := fun x : ClockIn F => (x.2.1.1.1.1.1:ℝ)+1
  have h : Budget T := fun x => by simp [T]
  have e : ∀ x : ClockIn F, (x.2.1.1.1.1.1:ℝ) ≤ T x := fun _ => by simp [T]
  have x := Fixed.var (F:=F) (X:=ClockIn F)
  have y := Fixed.var (F:=F) (X:=ClockIn F × ℕ)
  have v := y.fst.snd.fst.fst
  have r := x.snd.fst.fst.fst.fst
  have m := mark_cost v y.snd
  have w := wide_at_cost v y.snd
  have pin := w.branch m (v.fst.snd.fst.get y.snd)
  have key := r.fst.payTab (.num 0) pin id h e
  have grp := r.fst.payTab (.num 0) m id h e
  have vel := r.fst.payTab ((Fixed.bit false).pair (.int 0)) (w.pair (rate_cost v y.snd)) id h e
  have ar := x.fst.fst.fst.snd.fst.pair (x.fst.fst.fst.fst.snd.pair (.num 0))
  exact (r.paid id h).pair ((key.pair grp).pair (vel.pair (ar.paid id h)))

/-! Eliminate the represented stamp from the arguments of the start procedure. -/
abbrev Prep (F : Type) := (ℕ × ℕ × ℕ × ℕ) × Mem ℕ × Cabinet F
abbrev StateIn (F : Type) := Prep F × Carried F

def prep (x : Cabinet F) (n k d dim : ℕ) (base : Mem ℕ) : Prep F :=
  ((n,k,d,dim),base,thin x)

def attachClock (p : Code F (ClockIn F) Stream.Stamp) :
    Code F (StateIn F) (Source F) :=
  let h : Code F (StateIn F) _ := .seq .fst .fst
  let t : Code F (StateIn F) _ := .seq .fst .snd
  let x := t.seq .snd
  .pair (.pair h (.pair (t.seq .fst) (.pair x ((x.pair .snd).seq p)))) .snd

theorem attach_run (p : Code F (ClockIn F) Stream.Stamp)
    (x : Cabinet F) (n k d dim : ℕ) (base : Mem ℕ) (z : Carried F) :
    let r := p.run (thin x,priorState z)
    (attachClock p).run (prep x n k d dim base,priorState z) =
      ((setupAt x n k d dim base r.1,priorState z),r.2) := by
  simp only [attachClock,Code.run,prep,setupAt,zero_add,add_zero]

theorem clock_program (F : Type) [Field F] [DecidableEq F] :
    ∃ (a : Code F (StateIn F) (FirstPlan F)) (C : ℕ),
      ∀ {n : ℕ} {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
      {x : Cabinet F} {P : H → FamilyOut F (Fin n)} {w : Look R x P}
      {ρ base z d}, w.Initialized ρ base z →
      Ordered n x → mass n (Phys.Roll.layer x) ≤ d →
      ∀ k dim, let r := a.run (prep x n k d dim base,priorState z)
      BuiltAt w k d dim base ρ r.1 ∧ r.2 ≤ C*setupCost x n k d := by
  obtain ⟨p,A,h⟩ := paid_clock F
  obtain ⟨q,C,e⟩ := first_plan_program F
  refine ⟨(attachClock p).seq q,A+C,?_⟩
  intro n U H _ D R x P w ρ base z d g o l k dim
  let a := (thin x,priorState z)
  have u : (p.run a).1 = readClock a := (h a).1
  have t : (p.run a).2 ≤ A*(a.2.1.1.1.1.1+1) := by
    exact_mod_cast (show ((p.run a).2:ℝ) ≤ A*((a.2.1.1.1.1.1:ℝ)+1) from (h a).2)
  have m : a.2.1.1.1.1.1 = n := by
    simp only [a,priorState,g.map]
    exact w.state.root.data.length
  rw [m] at t
  obtain ⟨b,r⟩ := e g o l (clock_ok g) k dim
  simp only [Code.run,attach_run]
  rw [u,Nat.add_mul]
  exact ⟨b,Nat.add_le_add (t.trans (Nat.mul_le_mul_left _ ((Nat.le_succ _).trans
    (setup_bound x n k d).2.1))) r⟩

/-! Access to the current unmasked physical rectangle suffices to recover the tight matrix. Its source uses only the thin cabinet. -/
abbrev Screen (F : Type) := Drive F × Grid F

def filtered (a : Screen F) (i j : ℕ) : F :=
  let h := a.1.1.1.2.1
  let v := a.1.1.2
  if v i + v j = 0 then (if h i = h j then 0 else a.2 (i+1) (j+1)) else 0

def readLit (a : Screen F) : Data F :=
  let u := a.1.1.1
  (u.1,u.2.1,rectangle u.1.2 u.1.1 (filtered a),tab 0 u.1.1 (lightSource a.1))

/-! Each source coefficient is tested individually against its axis price and the stored source price. -/
theorem paid_source (F : Type) [Field F] [DecidableEq F] :
    Paid F id (fun y : Drive F => (litData y).2.2.2)
      (fun y => (y.1.1.1.1:ℝ)+1) := by
  let T := fun y : Drive F => (y.1.1.1.1:ℝ)+1
  have h : Budget T := fun _ => by simp [T]
  have x := Fixed.var (F:=F) (X:=Drive F)
  have y := Fixed.var (F:=F) (X:=Drive F × ℕ)
  have f := y.fst.fst
  have e := (y.fst.snd.fst.plus (f.snd.get y.snd)).sameInt (.int 0)
  have t := Fixed.by_test e (f.fst.snd.snd.snd.get y.snd) (.lit 0)
  exact x.fst.fst.fst.fst.payTab (.lit 0) t id h (fun _ => by simp)

theorem source_program (F : Type) [Field F] [DecidableEq F] :
    ∃ (a : Code F (Drive F) (Mem F)) (C : ℕ), ∀ y,
      (a.run y).1 = (litData y).2.2.2 ∧
      (a.run y).2 ≤ C*(y.1.1.1.1+1) := by
  obtain ⟨p,C,h⟩ := paid_source F
  refine ⟨p,C,fun y => ⟨(h y).1,?_⟩⟩
  exact_mod_cast (show ((p.run y).2:ℝ) ≤ C*((y.1.1.1.1:ℝ)+1) from (h y).2)

/-! The price test and the comparison of frozen hub labels are charged for every cell of the rectangle. -/
theorem paid_screen (F : Type) [Field F] [DecidableEq F] :
    Paid F id (readLit (F:=F)) (fun a => aspect a.1.1.1) := by
  let T := fun a : Screen F => aspect a.1.1.1
  have h : Budget T := fun _ => aspect_bound _
  have x := Fixed.var (F:=F) (X:=Screen F)
  have y := Fixed.var (F:=F) (X:=(Screen F × ℕ) × ℕ)
  have d := x.fst.fst.fst
  have v := y.fst.fst.fst.fst.snd
  have k := y.fst.fst.fst.fst.fst.snd.fst
  have i := y.fst.snd
  have j := y.snd
  have mask := (k.get i).eq (k.get j)
  have hot := ((v.get i).plus (v.get j)).sameInt (.int 0)
  have cell := (y.fst.fst.snd.get (i.inc (.num 1))).get (j.inc (.num 1))
  have r := Fixed.by_test hot (Fixed.by_test mask (.lit 0) cell) (.lit 0)
  have m := d.fst.snd.payRect d.fst.fst r id h (fun _ => aspect_box _)
  obtain ⟨p,C,e⟩ := source_program F
  have a : Paid F id (fun a : Screen F => (litData a.1).2.2.2) T := by
    refine ⟨.seq .fst p,C,fun a => ?_⟩
    have b : ((p.run a.1).2:ℝ) ≤ C*((a.1.1.1.1.1:ℝ)+1) := by
      exact_mod_cast (e a.1).2
    have l : (a.1.1.1.1.1:ℝ)+1 ≤ T a := by
      unfold T aspect
      nlinarith
    simp only [id,Code.run,zero_add]
    exact ⟨(e _).1,b.trans (mul_le_mul_of_nonneg_left l (by positivity))⟩
  exact (d.fst.paid id h).pair ((d.snd.fst.paid id h).pair (m.pair a))

/-! The seed is computed from the tight rectangle and a logarithm of its stored length. Numerical rows and source are dropped only after the seed computation. -/
theorem project_seed (F : Type) [Field F] [DecidableEq F] :
    Fixed F (priorState (F:=F)) := by
  have z := Fixed.var (F:=F) (X:=Carried F)
  have d := z.fst.fst.fst
  have t := Fixed.lit (F:=F) (X:=Carried F) 0
  have q := d.fst.pair (d.snd.fst.pair (t.empty.empty.pair t.empty))
  exact ((q.pair z.fst.fst.snd).pair z.fst.snd).pair z.snd

def boot (a : Screen F) : Carried F :=
  priorState (Front.seed (readLit a) (logFactor a.1.1.1.1.1))

theorem paid_boot (F : Type) [Field F] [DecidableEq F] :
    Paid F id (boot (F:=F)) (fun a => aspect a.1.1.1) := by
  let T := fun a : Screen F => aspect a.1.1.1
  have h : Budget T := fun _ => aspect_bound _
  let N := fun a : Screen F => a.1.1.1.1.1
  have l (a : Screen F) : (logFactor (N a):ℝ) ≤ T a := by
    have g : logFactor (N a) ≤ N a + 1 :=
      Nat.le_of_lt_succ (Nat.log_lt_self _ (by omega))
    refine (Nat.cast_le.mpr g).trans ?_
    push_cast
    unfold N T aspect
    nlinarith
  have u := Fixed.var (F:=F) (X:=Screen F)
  have c := (u.fst.fst.fst.fst.fst.asInt.paid id h).seq (NR53.paid_log F N h l)
  let z := fun a : Screen F => (readLit a,logFactor (N a))
  have v : Paid F id z T := (paid_screen F).pair c
  let y := fun a : Screen F => Front.seed (readLit a) (logFactor (N a))
  have q : Paid F z y T := by
    obtain ⟨p,C,e⟩ := Front.seed_program F
    refine ⟨p,C,fun a => ?_⟩
    obtain ⟨s,⟨r,j,b⟩,_⟩ := e (readLit a) (logFactor (N a))
    change p.run (z a) = s at r
    rw [r]
    refine ⟨j,?_⟩
    change (s.2:ℝ) ≤ C*(((readLit a).1.1+1:ℝ)*((readLit a).1.2+1:ℝ))
    exact_mod_cast b
  exact (v.seq q).seq ((project_seed F).paid y h)

theorem boot_program (F : Type) [Field F] [DecidableEq F] :
    ∃ (a : Code F (Screen F) (Carried F)) (C : ℕ), ∀ y,
      (a.run y).1 = boot y ∧
      (a.run y).2 ≤ C*((y.1.1.1.1.1+1)*(y.1.1.1.1.2+1)) := by
  obtain ⟨p,C,h⟩ := paid_boot F
  refine ⟨p,C,fun y => ⟨(h y).1,?_⟩⟩
  exact_mod_cast (show ((p.run y).2:ℝ) ≤ C*
    (((y.1.1.1.1.1:ℝ)+1)*((y.1.1.1.1.2:ℝ)+1)) from (h y).2)

/-! The scan controller receives the projected cabinet, physical numerical array and scalar sizes. The proofs of ordering and visibility do not form part of its input. -/
abbrev RawIn (F : Type) := Prep F × Grid F

def rawCost (x : Cabinet F) (n k d : ℕ) :=
  setupCost x n k d + (n+1)*(x.1.1.1.1.1.2+1)

def bootCode (p : Code F (Screen F) (Carried F)) :
    Code F (RawIn F) (StateIn F) :=
  let u : Code F (RawIn F) _ := .seq .fst (.seq .snd .snd)
  .pair .fst (.seq (.pair (u.seq (.seq .fst .fst)) .snd) p)

theorem boot_run (p : Code F (Screen F) (Carried F)) (a : Prep F) (f : Grid F) :
    let r := p.run (a.2.2.1.1,f)
    (bootCode p).run (a,f) = ((a,r.1),r.2) := by
  simp only [bootCode,Code.run,zero_add]

end

/-! The number of transitions is the predecessor of the number of dated records. The seed and the journal use the same computed count. -/
section
variable {σ : Stream.Stamp} {ds : List Alarm.Record} {f : Grid F}

/-! The horizon used for allocating the data structures can be any certified upper bound. The actual journal can stop after fewer transitions. -/

theorem shorter {v : Continuation F} (s : slotSafe J k n v) (h : l ≤ k) :
    slotSafe J l n v := by
  apply le_trans _ s
  unfold runway
  gcongr

end

end NR53.Front.Look.ScanEnv.Initial
