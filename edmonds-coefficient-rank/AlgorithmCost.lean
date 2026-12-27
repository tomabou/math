import AlgorithmData
import WSCertJourney

/-!
# Costed rank phases and the complete grid algorithm

The input of the compiled algorithm is a pencil and an indexed grid.
The fixed parameters s and L are shared by all dimensions and all fields.
No witness or choice of a pivot is supplied by the user.
-/

noncomputable section
set_option autoImplicit false
namespace BoundedRank.Algorithm

variable {F : Type} [Field F] [Height F] {r c n d g H G X W : ℕ}

theorem add_bound {x y : Point n F} {U V : ℕ} (hx : VBound U x) (hy : VBound V y) :
    VBound (U+V+1) (x+y) :=
  fun i => (ht_add _ _).trans (Nat.succ_le_succ (Nat.add_le_add (hx i) (hy i)))

def rankAtCost (r c n H X : ℕ) :=
  evalCost r c n H X + (LA.solveCost r c 0 1 1 (evalHeight n H X)+1) + 1

def certRankAt (H X : ℕ) :
    Cert F (fun q : Input r c n F × Point n F => InputBound H q.1 ∧ VBound X q.2)
      (fun q => (atVal q.1 q.2).rank) (rankAtCost r c n H X) :=
  (certEval H X).thenDo (certRank (evalHeight n H X)) (fun _ h => eval_bound h.1 h.2)

abbrev Instance (r c n g : ℕ) (F : Type) := Input r c n F × (Fin g → F)
abbrev Position (r c n g : ℕ) (F : Type) := Instance r c n g F × Point n F
abbrev Trials (r c n g : ℕ) (F : Type) := Position r c n g F × ℕ × Point n F
abbrev Arrays (d r c n g : ℕ) (F : Type) := Position r c n g F × ℕ × Data d n F

def InRange (H G : ℕ) (q : Instance r c n g F) : Prop :=
  InputBound H q.1 ∧ VBound G q.2

def TrialRange (H G W : ℕ) (q : Trials r c n g F) : Prop :=
  InRange H G q.1.1 ∧ VBound W q.2.2

def nextPoint (L : ℕ) (q : Trials r c n g F) :=
  select L q.1.1.1 q.1.1.2 q.2.1 q.1.2 q.2.2

def stepTest (q : Trials r c n g F) := trial q.1.1.1 q.2.1 q.2.2
def moveCost (n W G : ℕ) := 7+WS.pointAddCost n W G+1
def trialCost (r c n H G W : ℕ) :=
  4 + (5+moveCost n W G+1+rankAtCost r c n H (W+G+1)+1) + 1

def certTrial (H G W : ℕ) :
    Cert F (fun p : Trials r c n g F × Point n F =>
      TrialRange H G W p.1 ∧ VBound G p.2)
      (fun p => stepTest p.1 p.2) (trialCost r c n H G W) := by
  let x := Cert.id (F := F) (P := fun p : Trials r c n g F × Point n F =>
      TrialRange H G W p.1 ∧ VBound G p.2)
  let moved := (x.fst.snd.snd.pair x.snd).thenDo (WS.certPointAdd W G)
    (fun _ h => ⟨h.1.2,h.2⟩)
  let k := (x.fst.fst.fst.fst.pair moved).thenDo (certRankAt H (W+G+1))
    (fun _ h => ⟨h.1.1.1,add_bound h.1.2 h.2⟩)
  exact x.fst.snd.fst.lt k

def selectCost (L r c n g H G W : ℕ) :=
  WS.findCost L n g 4 (trialCost r c n H G W) + 3 + moveCost n W G + 1

def certSelect (L H G W : ℕ) :
    Cert F (fun q : Trials r c n g F => TrialRange H G W q) (nextPoint L)
      (selectCost L r c n g H G W) := by
  let P := fun q : Trials r c n g F => TrialRange H G W q
  let x := Cert.id (F := F) (P := P)
  let choose := WS.certFindSmall (p := stepTest) (H := G) L x.fst.fst.snd
    (fun _ h => h.1.2) (certTrial H G W)
  let y := Cert.id (F := F) (P := fun p : Trials r c n g F × Point n F =>
    P p.1 ∧ WS.findSmall L p.1.1.1.2 (stepTest p.1) = some p.2)
  let take := (y.fst.snd.snd.pair y.snd).thenDo (WS.certPointAdd W G)
    (fun _ h => ⟨h.1.2,WS.small_height h.1.1.2 (WS.findSmall_some h.2).1⟩)
  exact choose.optCase (x.fst.snd.restrict (fun _ h => h.1)) take

/-- Bound on one displacement from the saturation search. -/
def shiftSize (s : Budget d) (n G : ℕ) := count s n * (G+1)

def locate (s : Budget d) (L : ℕ) (q : Arrays d r c n g F) : Trials r c n g F :=
  (q.1, q.2.1, q.1.2 + WS.saturate s L q.1.1.2 q.2.2)

def ArrayRange (H G X T : ℕ) (q : Arrays d r c n g F) : Prop :=
  (InRange H G q.1.1 ∧ VBound X q.1.2) ∧ VBound T q.2.2

theorem locate_bound (s : Budget d) (L : ℕ) {T : ℕ} {q : Arrays d r c n g F}
    (h : ArrayRange H G X T q) :
    TrialRange H G (X+shiftSize s n G+1) (locate s L q) :=
  ⟨h.1.1,add_bound h.1.2 (WS.saturate_height s L _ h.1.1.2)⟩

def locateCost (s : Budget d) (L n g G X T : ℕ) :=
  let z := 8+WS.saturateCost s L n g T G+1
  let w := 3+z+1+WS.pointAddCost n X (shiftSize s n G)+1
  2+(3+w+1)+1

def certLocate (s : Budget d) (L H G X T : ℕ) :
    Cert F (fun q : Arrays d r c n g F => ArrayRange H G X T q)
      (locate s L) (locateCost s L n g G X T) := by
  let q := Cert.id (F := F) (P := fun q : Arrays d r c n g F => ArrayRange H G X T q)
  let z := (q.snd.snd.pair q.fst.fst.snd).thenDo (WS.certSaturate s L T G)
    (fun _ h => ⟨h.2,h.1.1.2⟩)
  let w := (q.fst.snd.pair z).thenDo (WS.certPointAdd X (shiftSize s n G))
    (fun _ h => ⟨h.1.2,WS.saturate_height s L _ h.1.1.2⟩)
  exact q.fst.pair (q.snd.fst.pair w)

def Ready (H G : ℕ) (q : Context d r c n g F) : Prop :=
  InRange H G q.1 ∧ BlockBound (LA.factorHeight r c H) q.2

def startPhase (u : Context d r c n g F × Point n F) : Arrays d r c n g F :=
  ((u.1.1,u.2),project u.1.2 (atVal u.1.1.1 u.2))

def arrayHeight (r c n H X : ℕ) :=
  coreHeight r c (LA.factorHeight r c H) (evalHeight n H X)

theorem start_bound {u : Context d r c n g F × Point n F}
    (h : Ready H G u.1 ∧ VBound X u.2) :
    ArrayRange H G X (arrayHeight r c n H X) (startPhase u) :=
  ⟨⟨h.1.1,h.2⟩,project_bound h.1.2 (eval_bound h.1.1.1 h.2)⟩

def startCost (d r c n H X : ℕ) :=
  let m := 7+evalCost r c n H X+1
  let p := 3+m+1+projectCost d r c n (LA.factorHeight r c H) (evalHeight n H X)+1
  6+p+1

def certStart (H G X : ℕ) :
    Cert F (fun u : Context d r c n g F × Point n F => Ready H G u.1 ∧ VBound X u.2)
      startPhase (startCost d r c n H X) := by
  let x := Cert.id (F := F) (P := fun u : Context d r c n g F × Point n F =>
    Ready H G u.1 ∧ VBound X u.2)
  let m := (x.fst.fst.fst.pair x.snd).thenDo (certEval H X) (fun _ h => ⟨h.1.1.1,h.2⟩)
  let p := (x.fst.snd.pair m).thenDo
    (certProject (LA.factorHeight r c H) (evalHeight n H X))
    (fun _ h => ⟨h.1.2,eval_bound h.1.1.1 h.2⟩)
  exact (x.fst.fst.pair x.snd).pair p

def phaseCost (s : Budget d) (L r c n g H G X : ℕ) :=
  startCost d r c n H X +
    (locateCost s L n g G X (arrayHeight r c n H X) +
      selectCost L r c n g H G (X+shiftSize s n G+1) + 1) + 1

def certPhase (s : Budget d) (L H G X : ℕ) :
    Cert F (fun u : Context d r c n g F × Point n F => Ready H G u.1 ∧ VBound X u.2)
      (fun u => phase s L u.1 u.2) (phaseCost s L r c n g H G X) := by
  let search := (certLocate (r := r) (c := c) (n := n) (g := g) (F := F)
    s L H G X (arrayHeight r c n H X)).thenDo
    (certSelect L H G (X+shiftSize s n G+1)) (fun _ h => locate_bound s L h)
  exact (certStart H G X).thenDo search (fun _ h => start_bound h)

def increment (s : Budget d) (n G : ℕ) := shiftSize s n G + G + 2
def reach (s : Budget d) (n G i : ℕ) := i * increment s n G

/-- The cumulative point grows additively, even over many rank phases. -/
theorem phase_bound (s : Budget d) (L : ℕ) {q : Context d r c n g F}
    {x : Point n F} (grid : VBound G q.1.2) (hx : VBound X x) :
    VBound (X + increment s n G) (phase s L q x) := by
  let a := project q.2 (atVal q.1.1 x)
  let z := WS.saturate s L q.1.2 a.2
  have hz : VBound (shiftSize s n G) z := WS.saturate_height s L _ grid
  change VBound _ ((WS.findSmall L q.1.2 (trial q.1.1 a.1 (x+z))).elim x (fun y => (x+z)+y))
  cases e : WS.findSmall L q.1.2 (trial q.1.1 a.1 (x+z)) with
  | none => exact fun i => (hx i).trans (Nat.le_add_right _ _)
  | some y =>
    have hy : VBound G y := WS.small_height grid (WS.findSmall_some e).1
    exact fun i => (add_bound (add_bound hx hz) hy i).trans (by unfold increment; omega)

def iterateCost (s : Budget d) (L r c n g H G : ℕ) :=
  WS.zeroCost n + (c+1)*(phaseCost s L r c n g H G (reach s n G c)+2)

def certIterate (s : Budget d) (L H G : ℕ) :
    Cert F (fun q : Context d r c n g F => Ready H G q)
      (fun q => (phase s L q)^[c] 0) (iterateCost s L r c n g H G) := by
  let I (i : ℕ) (_ : Context d r c n g F) (x : Point n F) := VBound (reach s n G i) x
  let body := certPhase (F := F) (r := r) (c := c) (n := n) (g := g) s L H G (reach s n G c)
  refine Cert.loop (P := fun q => Ready H G q) (step := phase s L) c I (WS.certZero n)
    (by intro q _ i; simp) (body.restrict ?_) ?_
  · rintro u ⟨hq,i,lt,hx⟩
    exact ⟨hq,fun j => (hx j).trans (Nat.mul_le_mul_right _ lt.le)⟩
  · intro i _ q hq x hx
    change VBound ((i+1)*increment s n G) _
    rw [Nat.succ_mul]
    exact phase_bound s L hq.1.2 hx

theorem iterate_bound (s : Budget d) (L : ℕ) {q : Context d r c n g F}
    (grid : VBound G q.1.2) (k : ℕ) :
    VBound (reach s n G k) ((phase s L q)^[k] 0) := by
  induction k with
  | zero => intro i; simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',reach,Nat.succ_mul]
    exact phase_bound s L grid ih

def answerCost (s : Budget d) (L r c n g H G : ℕ) :=
  let prep := 1+(3+stackCost d r c n H+1)+1
  let run := 3+iterateCost s L r c n g H G+1+rankAtCost r c n H (reach s n G c)+1
  prep + run + 1

/-- All heights in this certificate are bounds on input scalars only.
No rank assumption is needed to bound the program's running time. -/
def certAnswer (s : Budget d) (L H G : ℕ) :
    Cert F (fun w : Instance r c n g F => InRange H G w)
      (fun w => answer s L w.1 w.2) (answerCost s L r c n g H G) := by
  let q := Cert.id (F := F) (P := fun w : Instance r c n g F => InRange H G w)
  let prep := q.pair (q.fst.snd.thenDo (certStack d H) (fun _ h => h.1.2))
  let x := Cert.id (F := F) (P := fun w : Context d r c n g F => Ready H G w)
  let run := (x.fst.fst.pair (certIterate s L H G)).thenDo
    (certRankAt H (reach s n G c)) (fun w h => ⟨h.1.1,iterate_bound s L h.1.2 c⟩)
  exact prep.thenDo run (fun _ h => ⟨h,stack_bound h.1⟩)

section Polynomial
variable {Y : Type} {size R C N Grid Initial Step Reach : Y → ℕ}

theorem poly_rankAtCost (hr : PBound size R) (hc : PBound size C) (hn : PBound size N)
    (hh : PBound size Initial) (hx : PBound size Reach) :
    PBound size (fun y => rankAtCost (R y) (C y) (N y) (Initial y) (Reach y)) := by
  have h := LA.poly_solveCost hr hc (.const 0) (.const 1) (.const 1) (poly_evalHeight hn hh hx)
  exact ((poly_evalCost hr hc hn hh hx).add (h.add (.const 1))).add (.const 1)

theorem poly_selectCost (L : ℕ) (hr : PBound size R) (hc : PBound size C) (hn : PBound size N)
    (hg : PBound size Grid) (hh : PBound size Initial) (hv : PBound size Step)
    (hx : PBound size Reach) :
    PBound size (fun y => selectCost L (R y) (C y) (N y) (Grid y)
      (Initial y) (Step y) (Reach y)) := by
  let pc := fun m => PBound.const (s := size) m
  have moved := ((pc 7).add (WS.pbound_pointAddCost hn hx hv)).add (pc 1)
  have rank := poly_rankAtCost hr hc hn hh ((hx.add hv).add (pc 1))
  have cmp := ((pc 4).add (((((pc 5).add moved).add (pc 1)).add rank).add (pc 1))).add (pc 1)
  exact (((WS.pbound_findCost L hn hg (pc 4) cmp).add (pc 3)).add moved).add (pc 1)

theorem poly_phaseCost (s : Budget d) (L : ℕ) (hr : PBound size R)
    (hc : PBound size C) (hn : PBound size N) (hg : PBound size Grid)
    (hh : PBound size Initial) (hv : PBound size Step) (hx : PBound size Reach) :
    PBound size (fun y => phaseCost s L (R y) (C y) (N y) (Grid y)
      (Initial y) (Step y) (Reach y)) := by
  let pc := fun m => PBound.const (s := size) m
  have ht := LA.poly_factorHeight hr hc hh
  have hm := poly_evalHeight hn hh hx
  have hp := poly_projectCost (pc d) hr hc hn ht hm
  have hmat := ((pc 7).add (poly_evalCost hr hc hn hh hx)).add (pc 1)
  have hpr := ((((pc 3).add hmat).add (pc 1)).add hp).add (pc 1)
  have start := ((pc 6).add hpr).add (pc 1)
  have arr := poly_coreHeight hr hc ht hm
  have sat := WS.pbound_saturateCost s L hn hg arr hv
  have sh := (WS.pbound_count s hn).mul (hv.add (pc 1))
  have z := ((pc 8).add sat).add (pc 1)
  have w := ((((pc 3).add z).add (pc 1)).add (WS.pbound_pointAddCost hn hx sh)).add (pc 1)
  have find := ((pc 2).add (((pc 3).add w).add (pc 1))).add (pc 1)
  have pick := poly_selectCost L hr hc hn hg hh hv ((hx.add sh).add (pc 1))
  exact (start.add ((find.add pick).add (pc 1))).add (pc 1)

theorem poly_answerCost (s : Budget d) (L : ℕ) (hr : PBound size R)
    (hc : PBound size C) (hn : PBound size N) (hg : PBound size Grid)
    (hh : PBound size Initial) (hv : PBound size Step) :
    PBound size (fun y => answerCost s L (R y) (C y) (N y) (Grid y) (Initial y) (Step y)) := by
  let pc := fun m => PBound.const (s := size) m
  have st := poly_stackCost (pc d) hr hc hn hh
  have prep := ((pc 1).add (((pc 3).add st).add (pc 1))).add (pc 1)
  have sh := (WS.pbound_count s hn).mul (hv.add (pc 1))
  have hx := hc.mul ((sh.add hv).add (pc 2))
  have phase := poly_phaseCost s L hr hc hn hg hh hv hx
  have loop := (WS.pbound_zeroCost hn).add ((hc.add (pc 1)).mul (phase.add (pc 2)))
  have rank := poly_rankAtCost hr hc hn hh hx
  have run := ((((pc 3).add loop).add (pc 1)).add rank).add (pc 1)
  exact (prep.add run).add (pc 1)

end Polynomial
end BoundedRank.Algorithm
