import NR53.RobinBody
import NR53.GuillemotProgram
import NR53.InitLabWidthExposed
import NR53.InitLabRateResults
import NR53.InitLabRecorderEnd
import NR53.PinCost
import NR53.SteerCost

/-! For the initial contact map every address can be inspected once. All nonzero coefficients are recorded, and the initial candidate list contains every relabeled axis. -/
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

def launchShears (n : ℕ) (q : MapData F) : Reserve.Strand.Shears F :=
  collectShears (factorAt q) (serial n)

theorem launch_shears (w : Look R a.start P) :
    ShearsFor w (launchShears a.wide (contact a.start)) := by
  unfold launchShears
  refine ⟨fun i => ?_,(gather_spec _ blank_exact _).1,?_⟩
  · rw [collectShears]
    simp only [patch_read,serial_occurs,i.isLt,↓reduceIte]
    exact w.view.value i
  ext k
  rw [← Cue.occurs_iff,OrderTree.Log.Renew.axes,mem_image]
  change Reserve.hit (collectShears _ _).2 k ↔ _
  rw [collectShears_hit,serial_occurs]
  constructor
  · rintro ⟨e,v⟩
    let i : Fin a.wide := ⟨k,e⟩
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,fun z => v ((w.view.value i).trans z)⟩,rfl⟩
  rintro ⟨i,v,rfl⟩
  exact ⟨i.isLt,by rw [w.view.value];exact (mem_filter.mp v).2⟩

theorem launch_marked (w : Look R a.start P) : ScanEnv.Marked w (serial a.wide) :=
  fun i _ => (serial_occurs _ _).mpr i.isLt

theorem launch_edit_size {u : Reserve.Strand.Shears F} (h : ShearsFor w u) :
    (serial a.wide).1 + u.2.1.1 ≤ 2*a.wide := by
  rw [h.2.length]
  have l : w.injected.card ≤ a.wide := (card_le_univ _).trans_eq (Fintype.card_fin _)
  change a.wide + _ ≤ _
  omega

theorem paid_launch_shears (q : I → ℕ × MapData F) (h : Budget T)
    (l : ∀ i, ((q i).1:ℝ) ≤ T i) :
    Paid F q (fun i => launchShears (q i).1 (q i).2) T := by
  have u := (Paid.input (a:=q) (F:=F) (T:=T)).fst.seq (paid_serial h l)
  exact paid_collectShears (u:=fun i => factorAt (q i).2) (U:=fun _ => 1)
    u h (fun _ => le_rfl) (fun i => by rw [mul_one];exact l i)
    ((Front.factor_cost Fixed.left.snd Fixed.right).paid _ (fun _ => le_rfl))

/-! Prepare the initial shears, standby headers, visible drive and input row using only the thin launch, its grid and the controller's active-key index. -/
abbrev StartAux (F : Type) :=
  ((Reserve.Strand.Shears F × Ids) × Mem (Pile F)) × Brief F × Mem F

def auxScreen (z : Launch F × PriceIndex) : Initial.Screen F :=
  (z.1.2.1.1.1,z.1.2.2.1)

def makeAux (z : Launch F × PriceIndex) : StartAux F :=
  let x := z.1.2.1
  let n := x.1.1.1.1.1.1
  let d := readLit (auxScreen z)
  (((launchShears n (guided d),serial n),standby F n z.2.1.1),
    ((x.1.1.1.1,d.2.2.2),x.1.1.2.1,leftTime x),inputRowAt n x.1.1.1.1.2.2.2)

def initialAux (a : Track F) (A : PriceIndex) : StartAux F :=
  (((launchShears a.wide (contact a.start),serial a.wide),standby F a.wide A.1.1),
    brief a.start,inputRowAt a.wide a.start.1.1.1.1.2.2.2)

theorem aux_eq (h : Exposed a) (A : PriceIndex) :
    makeAux (a.launch,A) = initialAux a A := by
  have y : readLit (auxScreen (a.launch,A)) = litData a.start.1.1 := Width.exposed_screen h
  have n : a.launch.2.1.1.1.1.1.1.1 = a.wide := h.axes
  simp only [makeAux,y,n]
  rfl

/-! The full initial pass for the auxiliary state costs at most a constant times the size of the physical rectangle. -/
theorem paid_aux (F : Type) [Field F] [DecidableEq F] :
    Paid F id (makeAux (F:=F))
      (fun z => aspect (auxScreen z).1.1.1) := by
  let X := Launch F × PriceIndex
  let T := fun z : X => aspect (auxScreen z).1.1.1
  let n := fun z : X => z.1.2.1.1.1.1.1.1.1
  have h : Budget T := fun z => aspect_bound _
  have l (z) : (n z:ℝ) ≤ T z := by
    change (n z:ℝ) ≤ ((n z:ℝ)+1)*(((auxScreen z).1.1.1.1.2:ℝ)+1)
    exact (le_add_of_nonneg_right zero_le_one).trans
      (le_mul_of_one_le_right (by positivity) (by simp))
  have q := Fixed.var (F:=F) (X:=X)
  have x := q.fst.snd.fst
  have y := x.fst.fst.fst.fst
  have m := y.fst.fst
  have sc : Fixed F (auxScreen (F:=F)) := x.fst.fst.pair q.fst.snd.snd.fst
  have g := (sc.paid id h).seq ((paid_screen F).pull (auxScreen (F:=F)))
  have w := g.seq (Front.guided_cost _)
  have b := ((m.paid id h).pair w).seq (paid_launch_shears _ h l)
  have e := (m.paid id h).seq (paid_serial h l)
  have r := ((m.pair q.snd.fst.fst).paid id h).seq (paid_standby _ h l)
  have u := x.fst.fst.snd
  have d := ((y.paid id h).pair g.snd.snd.snd).pair ((u.fst.pair u.snd.fst).paid id h)
  have o := Fixed.var (F:=F) (X:=X × ℕ)
  have f := m.payTab (.lit 0) ((o.fst.seq y.snd.snd.snd).get o.snd) id h l
  exact ((b.pair e).pair r).pair (d.pair f)

theorem aux_program (F : Type) [Field F] [DecidableEq F] :
    ∃ (p : Code F (Launch F × PriceIndex) (StartAux F)) (C : ℕ),
      ∀ {a : Track F}, Exposed a → ∀ A,
      (p.run (a.launch,A)).1 = initialAux a A ∧
      (p.run (a.launch,A)).2 ≤ C*((a.wide+1)*(a.top+1)) := by
  obtain ⟨p,C,q⟩ := paid_aux F
  refine ⟨p,C,fun {a} h A => ⟨(q _).1.trans (aux_eq h A),?_⟩⟩
  have b : ((p.run (a.launch,A)).2:ℝ) ≤
      C*((a.start.1.1.1.1.1.1+1:ℝ)*(a.top+1:ℝ)) := (q _).2
  rw [h.axes] at b
  exact_mod_cast b

/-! The initial batch contains all persistent numerical handles, the pending edit lists, the active calendar, and the first pair of relay streams. No subsequent input is included. -/
abbrev StartOut (F : Type) :=
  ((ScanPlan × Basket) × Rates.Layout) ×
  (((Continuation F × Reserve.Strand.Shears F × Ids) × Initial.Ledger F × Mem (Pile F)) ×
    Brief F × Mem F) × Rates.Streams

def startLimit (a : Track F) := 44*(a.high * Width.width a)
def startLevel (a : Track F) := scanHeight a.wide (startLimit a)
def startUnit (a : Track F) := unitPrice a.wide (startLevel a) a.capacity

def startScheme (a : Track F) :=
  scheme a.wide (startLevel a) a.capacity a.start (10*Width.width a) a.ranking

def startShape (a : Track F) (s : Front.Archive.Wide.Seed F)
    (v : Continuation F) (u : Reserve.Strand.Shears F) (e : Ids)
    (q : Initial.Ledger F) (h : Mem (Pile F)) (r : Mem F) : StartOut F :=
  (((startScheme a,preparedKeys s a.start),Rates.arrange a),
    (((v,u,e),q,h),brief a.start,r),Rates.movesAt a 0)

def Started (p : Scanner F) (g : Initial.Recorder F)
    (w : Look R a.start P) (s : Front.Archive.Wide.Seed F) (out : StartOut F)
    (time bound : ℕ) : Prop :=
  ∃ (v : Continuation F) (u : Reserve.Strand.Shears F) (e : Ids)
    (q : Initial.Ledger F) (h : Mem (Pile F)) (r : Mem F) (S : Finset ℕ),
    out = startShape a s v u e q h r ∧
    Carries w (startLevel a) a.ranking (initialOrder a.start) S v ∧
    slotSafe (startLevel a) (startLimit a) a.wide v ∧
    ShearsFor w u ∧ ScanEnv.Marked w e ∧ Initial.Maintains w a.start 0 q ∧
    Standby w h ∧ HoldsRow w r ∧
    time + p.reserveAt w (startLevel a) a.capacity (initialOrder a.start) S +
      g.fund w (startUnit a) 0 q + e.1 + u.2.1.1 ≤ bound

/-! Group the three independent preparations and perform the auxiliary pass with the actual continuation from the first one. -/
abbrev BatchInitCode (F : Type) [Field F] [DecidableEq F] :=
  Code F (Width.Input F) (ℕ × FirstPlan F)
abbrev KeyCode (F : Type) [Field F] [DecidableEq F] :=
  Code F (Branched.Refill.Fast.Frozen.Bank F × Cabinet F) Basket
abbrev AuxCode (F : Type) [Field F] [DecidableEq F] :=
  Code F (Launch F × PriceIndex) (StartAux F)
abbrev Primed (F : Type) := (Launch F × FirstPlan F) × Basket × Rates.Layout

def readBatch (p : BatchInitCode F) (k : KeyCode F) (r : Rates.Program F) :
    Code F (Width.Input F) (Primed F) :=
  let y : Code F (Width.Input F) _ := .seq .snd (.seq .fst .fst)
  let x : Code F (Width.Input F) _ := .seq .fst (.seq .snd .fst)
  .pair (.pair .fst (.seq p .snd)) (.pair (.seq (.pair y x) k) (.seq .fst r.setup))

theorem readBatch_run (p : BatchInitCode F) (k : KeyCode F) (r : Rates.Program F)
    (x : Launch F) (s : Front.Archive.Wide.Seed F) :
    let t := p.run (x,s)
    let e := k.run (s.1.1,x.2.1)
    let j := r.setup.run x
    (readBatch p k r).run (x,s) = (((x,t.1.2),e.1,j.1),t.2+(e.2+j.2)) := by
  simp only [readBatch,Code.run,zero_add,add_zero]

def scopeCode (F : Type) [Field F] [DecidableEq F] :
    Code F (Continuation F) PriceIndex :=
  .pair (.seq .snd (.seq .fst (.seq .fst .fst))) (.seq .fst .fst)

theorem scopeCode_run (v : Continuation F) :
    (scopeCode F).run v = (scopeOf v,0) := rfl

def widenBatch (u : AuxCode F) : Code F (Primed F) (Primed F × StartAux F) :=
  let x : Code F (Primed F) _ := .seq .fst .fst
  let v : Code F (Primed F) _ := .seq .fst (.seq .snd .snd)
  .pair .id (.seq (.pair x (.seq v (scopeCode F))) u)

theorem widenBatch_run (u : AuxCode F) (x : Primed F) :
    let r := u.run (x.1.1,scopeOf x.1.2.2)
    (widenBatch u).run x = ((x,r.1),r.2) := by
  simp only [widenBatch,Code.run,scopeCode_run,zero_add]

/-! The recorder and the speed update receive their common price index by projection from the computed continuation. -/
def batchParts (t : Primed F) (u : StartAux F) (q : Initial.Ledger F) (y : Rates.Streams) :
    StartOut F :=
  (((t.1.2.1,t.2.1),t.2.2),(((t.1.2.2,u.1.1),q,u.1.2),u.2),y)

def firstTouch (t : Primed F) (u : StartAux F) : Initial.FirstTouch F :=
  (t.1.1.1.2.1,t.1.1.2.1.2,scopeOf t.1.2.2,u.1.1.1.1)

def finishBatch (g : Initial.Recorder F) (r : Rates.Program F) :
    Code F (Primed F × StartAux F) (StartOut F) :=
  let t : Code F (Primed F × StartAux F) _ := .fst
  let u : Code F (Primed F × StartAux F) _ := .snd
  let a := t.seq (.seq .fst .fst)
  let v := t.seq (.seq .fst (.seq .snd .snd))
  let f := v.seq (scopeCode F)
  let d := t.seq (.seq .snd .snd)
  let n := a.seq (.seq .fst (.seq .snd .fst))
  let piles := a.seq (.seq .snd (.seq .fst .snd))
  let s := u.seq (.seq .fst .fst)
  let b := s.seq (.seq .fst .fst)
  let z := t.seq (.seq .fst (.seq .snd .fst))
  let k := t.seq (.seq .snd .fst)
  let h := u.seq (.seq .fst .snd)
  let q := (n.pair (piles.pair (f.pair b))).seq g.first
  .pair ((z.pair k).pair d) (.pair (((v.pair s).pair (q.pair h)).pair (u.seq .snd))
    ((d.pair f).seq r.first))

theorem finishBatch_run (g : Initial.Recorder F) (r : Rates.Program F)
    (t : Primed F) (u : StartAux F) :
    let q := g.first.run (firstTouch t u)
    let y := r.first.run (t.2.2,scopeOf t.1.2.2)
    (finishBatch g r).run (t,u) = (batchParts t u q.1 y.1,q.2+y.2) := by
  simp only [finishBatch,Code.run,scopeCode_run,batchParts,firstTouch,zero_add,add_zero]

def startCode (p : BatchInitCode F) (k : KeyCode F) (u : AuxCode F)
    (g : Initial.Recorder F) (r : Rates.Program F) :
    Code F (Width.Input F) (StartOut F) :=
  ((readBatch p k r).seq (widenBatch u)).seq (finishBatch g r)

theorem startCode_run (p : BatchInitCode F) (k : KeyCode F) (u : AuxCode F)
    (g : Initial.Recorder F) (r : Rates.Program F) (x : Launch F) (s : Front.Archive.Wide.Seed F) :
    let t := p.run (x,s)
    let e := k.run (s.1.1,x.2.1)
    let j := r.setup.run x
    let z : Primed F := ((x,t.1.2),e.1,j.1)
    let c := u.run (x,scopeOf t.1.2.2)
    let q := g.first.run (firstTouch z c.1)
    let y := r.first.run (j.1,scopeOf t.1.2.2)
    (startCode p k u g r).run (x,s) =
      (batchParts z c.1 q.1 y.1,t.2+(e.2+j.2)+c.2+(q.2+y.2)) := by
  simp only [startCode,Code.run,readBatch_run,widenBatch_run,finishBatch_run]

/-! The one-time payment includes both remaining credits and the sizes of the initial edit queues. Capacity enters this estimate only in the launch term. -/
def startWork (a : Track F) (N : ℕ) := totalWork a.high N a.window * logFactor N
def startFactor (A K R C G : ℕ) :=
  A + K*10001 + R*40 + C + (3*G+1)*3360000801 + 2

theorem batch_charge {A K R C G t e j c q y b f d u : ℕ}
    (h : Bounds a.start a.wide (startLimit a) (10*Width.width a) a.high N a.window)
    (l : Archive.Wide.capacity s ≤ 10000*N*a.high)
    (a₀ : t+b ≤ A*totalWork a.high N a.window)
    (a₁ : e ≤ K*(Archive.Wide.capacity s+1))
    (a₂ : j+y ≤ (R*40)*(a.high*N*logFactor N))
    (a₃ : c ≤ C*((a.wide+1)*(a.top+1)))
    (a₄ : q+f ≤ ((3*G+1)*3360000801)*startWork a N)
    (a₅ : d+u ≤ 2*a.wide) :
    t+(e+j)+c+(q+y)+b+f+d+u ≤ startFactor A K R C G*startWork a N := by
  let Z := startWork a N
  have w : totalWork a.high N a.window ≤ Z :=
    Nat.le_mul_of_pos_right _ (logFactor_pos _)
  have v := h.volume_le.trans w
  have m := (base_volume a.high N).trans v
  have n : a.wide+1 ≤ Z := h.axes.trans (h.tall.trans m)
  have i : Archive.Wide.capacity s+1 ≤ 10001*Z := by
    rw [show 10000*N*a.high = 10000*(a.high*N) by ring] at l
    omega
  have o : (a.wide+1)*(a.top+1) ≤ Z := (Nat.mul_comm _ _).le.trans (h.area.trans m)
  have z := (log_volume a.high N).trans v
  calc
    _ = (t+b)+e+(j+y)+c+(q+f)+(d+u) := by ring
    _ ≤ A*Z+K*(10001*Z)+(R*40)*Z+C*Z+((3*G+1)*3360000801)*Z+2*Z :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
        (Nat.add_le_add (a₀.trans (Nat.mul_le_mul_left _ w)) (a₁.trans (Nat.mul_le_mul_left _ i)))
        (a₂.trans (Nat.mul_le_mul_left _ z))) (a₃.trans (Nat.mul_le_mul_left _ o))) a₄)
        (a₅.trans (Nat.mul_le_mul_left _ ((Nat.le_succ _).trans n)))
    _ = _ := by unfold startFactor Z;ring

end NR53.Phys.Uncut.Timeline.Track.Incremental
