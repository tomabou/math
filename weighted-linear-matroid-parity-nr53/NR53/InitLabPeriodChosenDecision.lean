import NR53.InitLabPeriodAdjustData
import NR53.InitLabPeriodChosenScan
import NR53.BranchesPaid
import NR53.InitLabPeriodRepeatPrice

/-! Bucket accumulation in one pass over row addresses. The row totals are valid even on coincident addresses. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Front Phys Ordinary UpperFile Wedge Spin Spin.Deferred Recovery.Extract Substitute.Pool
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {Q : I → ℕ} {N u rank H d r m n : ℕ} {δ : ℝ}
namespace Bound
open Restitch
variable {k K N₀ j₀ : ℕ} {e : Stock.Engine F k δ} {X : Type}

def spread (live : Mem Bool) (addr f : Mem ℕ) :=
  scan (fun _ => (0:ℕ)) fun j m =>
    if live j then store m (addr j) (m (addr j) + f j) else m

theorem spread_sum (live : Mem Bool) (addr f : Mem ℕ) (d i : ℕ) :
    spread live addr f d i = totalN d (fun j =>
      if live j && decide (addr j = i) then f j else 0) := by
  rw [← totalN_scan]
  induction d with
  | zero => rfl
  | succ d ih =>
    change (if live d then store (spread live addr f d) (addr d)
      (spread live addr f d (addr d) + f d) else spread live addr f d) i =
      scan 0 _ (d+1)
    rw [scan,← ih]
    by_cases h : live d = true
    · by_cases z : addr d = i
      · simp [h,z]
      rw [ite_eq_left h,store_other _ _ (Ne.symm z)]
      simp [z]
    simp [h]

theorem spread_adds (live : Mem Bool) (addr f : Mem ℕ) (n d : ℕ) :
    tab 0 n (spread live addr f d) = adds n d live addr f := by
  exact congrArg (tab 0 n) (funext (spread_sum live addr f d))

abbrev Signals := ℕ × ℕ × Mem Bool × Mem ℕ × Mem ℕ

theorem paid_adds (s : I → Signals) (h : Budget T)
    (width : ∀ i, ((s i).1:ℝ) ≤ T i)
    (rows : ∀ i, ((s i).2.1:ℝ) ≤ T i) :
    Paid F s (fun i => adds (s i).1 (s i).2.1 (s i).2.2.1 (s i).2.2.2.1
      (s i).2.2.2.2) T := by
  have v := Fixed.var (F:=F) (X:=Signals)
  have x := Fixed.var (F:=F) (X:=(Signals × ℕ) × Mem ℕ)
  have a := x.fst.fst.snd.snd
  have j := a.snd.fst.get x.fst.snd
  have r := (a.fst.get x.fst.snd).branch
    (x.snd.put j ((x.snd.get j).inc (a.snd.snd.get x.fst.snd))) x.snd
  have b := v.snd.fst.payScan (Fixed.num 0).empty r s h rows
  have w := Fixed.var (F:=F) (X:=(ℕ × Mem ℕ) × ℕ)
  have y := ((v.fst.paid s h).pair b).seq
    (Fixed.left.payTab (.num 0) (w.fst.snd.get w.snd) _ h width)
  exact y.congr (fun i => spread_adds (s i).2.2.1 (s i).2.2.2.1
    (s i).2.2.2.2 (s i).1 (s i).2.1)

/-! Rewrite the price column once. All thin stack arrays are carried unchanged. -/
abbrev AdjustJob (F : Type) := Depot F × ℕ × Mem Bool × Mem ℕ × Mem ℕ

theorem paid_adjustDepot (u : I → AdjustJob F) (h : Budget T)
    (width : ∀ i, ((u i).1.1.1.1.1.1:ℝ) ≤ T i)
    (rows : ∀ i, ((u i).2.1:ℝ) ≤ T i) :
    Paid F u (fun i => adjustDepot (u i).1 (u i).2.1 (u i).2.2.1
      (u i).2.2.2.1 (u i).2.2.2.2) T := by
  have x := Paid.input (F:=F) (a:=u) (T:=T)
  have y := x.fst.fst.fst
  have z := (y.fst.fst.fst.pair x.snd).seq (paid_adds _ h width rows)
  have r := Fixed.var (F:=F) (X:=PricedData F × Mem ℕ)
  have s := Fixed.var (F:=F) (X:=(PricedData F × Mem ℕ) × ℕ)
  have j := (s.fst.fst.snd.get s.snd).plus
    ((Fixed.num 2).scale (s.fst.snd.get s.snd).asInt)
  have c := (y.pair z).seq (r.fst.fst.fst.fst.payTab (.int 0) j _ h width)
  exact ((y.fst.pair c).pair x.fst.fst.snd).pair x.fst.snd

theorem adjusted_render (a : Kit F) (d : ℕ) (m : Mem Bool) (f : Mem ℕ) :
    let old := a.render
    let k := a.adjust d m f
    let p := Uncut.thinPacket k.sheet.1
    let y := (p,old.2.2.2.2)
    k.render =
      (k,(Bottom.refresh y k.table,old.2.1.2),(p,old.2.2.1.2),y) := by rfl

/-! A linear pass over addresses, followed by a pass over the displayed axes, pays for the synchronized header update. -/
set_option maxHeartbeats 580000 in
theorem Kit.paid_adjust (x : I → Kit F) (d : I → ℕ) (m : I → Mem Bool) (f : I → Mem ℕ)
    (h : Budget T)
    (width : ∀ i, ((x i).depot.1.1.1.1.1:ℝ) ≤ T i)
    (rows : ∀ i, (d i:ℝ) ≤ T i) :
    Paid F (fun i => ((x i).render,d i,m i,f i))
      (fun i => ((x i).adjust (d i) (m i) (f i)).render) T := by
  let input := fun i => ((x i).render,d i,m i,f i)
  have u := Paid.input (F:=F) (a:=input) (T:=T)
  have k := u.fst.fst
  have q := k.snd.snd.snd.fst.snd.snd
  have job := k.fst.snd.pair (u.snd.fst.pair (u.snd.snd.fst.pair (q.pair u.snd.snd.snd)))
  have z := job.seq (paid_adjustDepot _ h width rows)
  have out : Paid F input (fun i => (x i).adjust (d i) (m i) (f i)) T :=
    (k.fst.fst.pair z).pair k.snd
  have p := (out.thenFixed Kit.fixed_sheet h).fst.thenFixed Uncut.thin_packet h
  have y := p.pair u.fst.snd.snd.snd.snd
  have table := (y.pair k.snd.snd.snd.snd).seq (Bottom.paid_refresh _ h width)
  have r := out.pair ((table.pair u.fst.snd.fst.snd).pair
    ((p.pair u.fst.snd.snd.fst.snd).pair y))
  exact r.congr (fun i => (adjusted_render (x i) (d i) (m i) (f i)).symm)

theorem Turn.paid_adjust (a : I → Turn F) (f : I → Mem ℕ)
    (h : Budget T)
    (width : ∀ i, ((a i).kit.depot.1.1.1.1.1:ℝ) ≤ T i)
    (rows : ∀ i, ((a i).params.2.1:ℝ) ≤ T i) :
    Paid F (fun i => ((a i).source,f i))
      (fun i => ((a i).adjust (f i)).source) T := by
  have u := Paid.input (F:=F) (a:=fun i => ((a i).source,f i)) (T:=T)
  have p := u.fst.snd.snd.fst.snd
  have k := u.fst.fst.pair (p.fst.pair (p.snd.fst.snd.pair u.snd))
  exact (k.seq (Kit.paid_adjust (kit ∘ a) _ _ _ h width rows)).pair u.fst.snd

/-! Pay the idle correction, physical unit, arrival scan and next control bits from the same state transition. -/
namespace Turn
variable {a : Turn F} {x : I → Turn F}
  {M j H₀ N₁ R₀ : I → ℕ}
variable {w z i : ℕ}
variable {f : Mem ℕ} {cut : ℕ} {c : I → ℕ} {fee : I → Mem ℕ}

abbrev Endpoint (F : Type) := Header F × ℕ × Bool

def advanced (a : Turn F) (f : Mem ℕ) (cut i : ℕ) : Endpoint F :=
  let r := (a.adjust f).rested
  (r.source,i+1,decide (i+1 = cut) || arrival r.kit.sheet)

set_option maxHeartbeats 750000 in
theorem paid_advanced (x : I → Turn F) (fee : I → Mem ℕ) (c j u N : I → ℕ)
    (g : ∀ i, Kit.Quota ((x i).adjust (fee i)).kit (u i) (N i))
    (d : ∀ i, (x i).params.2.1 ≤ (u i)^12) :
    Paid F (fun i => (((x i).source,fee i),c i,j i))
      (fun i => (x i).advanced (fee i) (c i) (j i))
      (fun i => unitWork (u i) (N i)) := by
  let src := fun i => (((x i).source,fee i),c i,j i)
  let T₀ := fun i => unitWork (u i) (N i)
  have h : Budget T₀ := fun i => (g i).pos
  have w (i) : ((x i).kit.depot.1.1.1.1.1:ℝ) ≤ T₀ i :=
    (Nat.cast_le.mpr (g i).width).trans
      (le_mul_of_one_le_left (Nat.cast_nonneg _)
        (one_le_pow₀ (Nat.one_le_cast.mpr (g i).positive)))
  have r (i) : ((x i).params.2.1:ℝ) ≤ T₀ i := by
    have b : ((x i).params.2.1:ℝ) ≤ (u i:ℝ)^12 := by exact_mod_cast d i
    exact b.trans (le_mul_of_one_le_right (by positivity) (Nat.one_le_cast.mpr (g i).space))
  let y := fun i => ((x i).adjust (fee i)).kit
  have v := Paid.input (F:=F) (a:=src) (T:=T₀)
  have t := v.fst.seq (paid_adjust x fee h w r)
  have m := t.fst.seq (Kit.program y g)
  have n := m.seq (paid_signal y g)
  have a := Fixed.var (F:=F) (X:=ℕ × ℕ)
  have k := a.snd.inc (.num 1)
  have b := v.snd.thenFixed k h
  have p := v.snd.thenFixed (k.eq a.fst) h
  have l := Fixed.var (F:=F) (X:=Bool × Bool)
  exact (m.pair t.snd).pair (b.pair ((p.pair n).thenFixed (l.fst.either l.snd) h))

/-! Identify the frozen endpoint of a completed walk in the bounded loop. -/
def haltState (a : Turn F) (f : Mem ℕ) (w i : ℕ) : Endpoint F :=
  let j := min i (a.steps w)
  ((a.atChosen f j).source,j,decide (j = w))

def reached (a : Turn F) (f : Mem ℕ) (w : ℕ) : Endpoint F :=
  ((a.runChosen f w).source,a.steps w,a.arrived w)

theorem halt_zero (t : Passage a f cut w N) :
    (a.source,0,decide (cut = 0)) = a.haltState f w 0 := by
  have v : cut = 0 ↔ w = 0 := ⟨fun h => Nat.eq_zero_of_le_zero (t.bound.trans_eq h),t.zero⟩
  simp [haltState,atChosen,v,eq_comm]

theorem halt_last (t : Passage a f cut w N) :
    a.haltState f w (a.steps cut) = a.reached f w := by
  have e : a.steps w = w ↔ a.remaining w = 0 := by rw [remaining,steps]; omega
  simp only [haltState,min_eq_right (a.steps_le t.bound),e,reached,runChosen,arrived]

theorem halt_same (h : (a.haltState f w i).2.2 = true) :
    a.haltState f w i = a.haltState f w (i+1) := by
  simp only [haltState,decide_eq_true_eq] at h
  have e : min i (a.steps w) = min (i+1) (a.steps w) := by
    unfold steps at *
    omega
  rw [haltState,haltState,e]

theorem halt_low (m : i < a.steps cut)
    (h : (a.haltState f w i).2.2 ≠ true) : i < a.steps w := by
  simp only [haltState] at h
  have z : min i (a.steps w) ≠ w := fun e => h (decide_eq_true e)
  unfold steps at *
  omega

theorem halt_advance (t : Passage a f cut w N) (m : i < a.steps w) :
    (a.atChosen f i).advanced f cut i = a.haltState f w (i+1) := by
  have g : a.stoppedAt f cut (i+1) = decide (i+1 = w) := by
    rw [Bool.eq_iff_iff,decide_eq_true_eq]
    exact t.test _ (Nat.succ_pos i) m
  rw [haltState,min_eq_left (show i+1 ≤ a.steps w from m)]
  exact congrArg (fun r => ((a.atChosen f (i+1)).source,i+1,r)) g

/-! A guarded iteration reads the completion bit before touching the stacks. The completed branch holds the previous header. -/
section

abbrev Source (F : Type) := (Header F × Mem ℕ) × ℕ

def motionInput (a : Turn F) (f : Mem ℕ) (cut : ℕ) : Source F :=
  ((a.source,f),cut)

variable (x : I → Turn F) (fee : I → Mem ℕ) (c w N : I → ℕ)
  (g : ∀ i, Passage (x i) (fee i) (c i) (w i) (N i))
include g

set_option maxHeartbeats 1220000 in
theorem paid_guard :
    let n := fun i => (x i).steps (c i)
    Paid F (fun h : Tick n =>
      (((x h.1).motionInput (fee h.1) (c h.1),h.2.val),
        (x h.1).haltState (fee h.1) (w h.1) h.2.val))
      (fun h => (x h.1).haltState (fee h.1) (w h.1) (h.2.val+1))
      (fun h => unitWork (x h.1).scale (N h.1)) := by
  intro n
  let s := fun h : Tick n => (x h.1).haltState (fee h.1) (w h.1) h.2.val
  let b := fun h : Tick n =>
    (((x h.1).motionInput (fee h.1) (c h.1),h.2.val),s h)
  let U := fun h : Tick n => unitWork (x h.1).scale (N h.1)
  have budget : Budget U := fun h => (g h.1).charged
  have z := Paid.input (F:=F) (a:=b) (T:=U)
  apply Paid.split (p:=fun h => (s h).2.2) budget z.snd.snd.snd
  · exact (z.snd.pull (fun j : {h // (s h).2.2 = true} => j.val)).congr
      (fun j => halt_same j.property)
  let A := {h : Tick n // (s h).2.2 ≠ true}
  let f := fun j : A => j.val.1
  let d := fun j : A => j.val.2.val
  have hj (j : A) : d j < (x (f j)).steps (w (f j)) :=
    halt_low (cut:=c (f j)) (f:=fee (f j)) j.val.2.isLt j.property
  have a := z.pull (fun j : A => j.val)
  let y := fun j : A => (x (f j)).atChosen (fee (f j)) (d j)
  have r := a.snd.fst.congr (f:=fun j => (y j).source) (fun j => by
    change ((x (f j)).atChosen (fee (f j)) (min (d j) ((x (f j)).steps (w (f j))))).source = _
    rw [min_eq_left (hj j).le])
  have h₀ := (r.pair a.fst.fst.fst.snd).pair (a.fst.fst.snd.pair a.fst.snd)
  have h₁ := paid_advanced y (fee ∘ f) (c ∘ f) d (scale ∘ x ∘ f) (N ∘ f)
    (fun j => (g (f j)).quota _ (hj j)) (fun j => by
      have q : (y j).params = (x (f j)).params :=
        congrArg (fun t => t.2.1) ((x (f j)).kept_chosen (fee (f j)) (d j)).2
      rw [q]
      exact (g (f j)).rows)
  exact (h₀.seq h₁).congr fun j => halt_advance (g (f j)) (hj j)

end

/-! Advance without knowing the width. The visible loop bound is the earlier of the edge clock and the period clock. -/
section
variable (x : I → Turn F) (fee : I → Mem ℕ) (c w N : I → ℕ)
  (g : ∀ i, Passage (x i) (fee i) (c i) (w i) (N i))

include g

theorem paid_chosen :
    Paid F (fun i => (x i).motionInput (fee i) (c i))
      (fun i => (x i).reached (fee i) (w i))
      (fun i => (x i).movement (c i) (N i)) := by
  let a := fun i => (x i).motionInput (fee i) (c i)
  let n := fun i => (x i).steps (c i)
  let s := fun i => (x i).haltState (fee i) (w i)
  let U := fun i => unitWork (x i).scale (N i)
  let T₀ := fun i => (x i).movement (c i) (N i)
  have base : Budget U := fun i => (g i).charged
  have b : Budget T₀ := fun i => one_le_mul_of_one_le_of_one_le (by simp) (base i)
  have k := Paid.input (F:=F) (a:=a) (T:=T₀)
  have d := (k.fst.fst.pair k.snd).thenFixed fixed_count b
  have y := Fixed.var (F:=F) (X:=Source F)
  have p := (y.fst.fst.pair ((Fixed.num 0).pair (y.snd.eq (.num 0)))).paid a b
  have h := p.congr (f:=fun i => s i 0) (fun i => halt_zero (g i))
  have l (i) : (n i:ℝ)*U i ≤ (↑(1:ℕ):ℝ)*T₀ i := by
    rw [Nat.cast_one,one_mul]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (zero_le_one.trans (base i))
  have r := Paid.loop (n:=n) (s:=s) b base 1 l d h (paid_guard x fee c w N g)
  exact r.congr (fun i => halt_last (g i))

end

/-! Search credit covers all elementary tests through the public edge clock, even when the true contact time is smaller. -/
section

structure Charged (e : Stock.Engine F k δ) (a : Turn F) (K M N j rank H : ℕ) : Prop where
  search : Rated e a K M j
  space : 200*N ≤ M
  valid : Reversal.Valid (a.reversal e) rank H N
  price : Reversal.Priced k j a.scale (a.reversal e).cargo.short a.request

structure Checkpoint (e : Stock.Engine F k δ) (a : Turn F) (K M N j rank H : ℕ)
    (f : Mem ℕ) (cut w : ℕ) : Prop where
  motion : Passage a f cut w N
  check : Charged e (a.runChosen f w) K M N j rank H

def visitCost (a : Turn F) (f : Mem ℕ) (k : ℕ) (δ : ℝ) (w M j : ℕ) :=
  (a.runChosen f w).cost k δ M j

theorem scale_run (a : Turn F) (f : Mem ℕ) (w : ℕ) :
    (a.runChosen f w).scale = a.scale := a.scale_chosen f _

variable (g : Checkpoint e a K N₀ N j₀ rank H f cut w) (h : 0 < δ)
include g h

theorem Checkpoint.funds : 1 ≤ a.visitCost f k δ w N₀ j₀ :=
  g.check.search.funds h

theorem Checkpoint.floor : (↑(3*a.scale^14*N₀:ℕ):ℝ) ≤ a.visitCost f k δ w N₀ j₀ := by
  have r := cost_capacity (a.runChosen f w) k h N₀ j₀ g.check.search.positive
  rwa [scale_run] at r

theorem Checkpoint.movement_le : a.movement cut N ≤ a.visitCost f k δ w N₀ j₀ := by
  have t : a.steps cut + 1 ≤ 3*a.scale^2 := by
    have r : 0 < a.scale^2 := pow_pos g.motion.positive _
    unfold steps
    omega
  have r : N ≤ N₀ := by have := g.check.space; omega
  have b := Nat.mul_le_mul t (Nat.mul_le_mul_left (a.scale^12) r)
  rw [show 3*a.scale^2 * (a.scale^12*N₀) = 3*a.scale^14*N₀ by ring] at b
  simpa only [movement,unitWork,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_pow]
    using (Nat.cast_le.mpr b).trans (g.floor h)

theorem Checkpoint.cap_le : (a.cap:ℝ) ≤ a.visitCost f k δ w N₀ j₀ := by
  have z : (a.runChosen f w).settings = a.settings :=
    congrArg Prod.fst (a.kept_chosen f (a.steps w)).2
  have y := g.check.search.rows
  rw [z] at y
  have q := Nat.pow_le_pow_right g.motion.positive (by decide : 2 ≤ 14)
  have r := Nat.mul_le_mul_right N₀ (show 1 ≤ a.scale^14 from one_le_pow₀ g.motion.positive)
  have s := Nat.mul_le_mul_left (a.scale^14) (show 1 ≤ N₀ from g.check.search.ambient)
  refine le_trans (Nat.cast_le.mpr ?_) (g.floor h)
  rw [mul_assoc]
  unfold cap
  omega

end

/-! Defer the next price movement until the next motion request. All early exits use a physical reversal. -/
section

def laterIssue (a : Turn F) (e : Stock.Engine F k δ) (go : Bool) :=
  (a.charges e,go,if a.material e go then (a.reversal e).result
    else park a.kit.render a.book a.params.2.2.1)

def reroute (a : Turn F) (e : Stock.Engine F k δ) (go : Bool) :=
  let t := a.laterIssue e go
  let u := t.2.2
  (t,u.1,a.settings,(a.params.1,a.params.2.1,u.2.2.2.1,a.params.2.2.2),u.2.1)

def report (a : Turn F) (e : Stock.Engine F k δ) (f : Mem ℕ) (w : ℕ) (p : Bool) :
    Proposal F :=
  let r := a.runChosen f w
  ((r.reroute e (r.within && p),a.steps w,a.arrived w),r.source)

def checkInput (a : Turn F) (e : Stock.Engine F k δ) (f : Mem ℕ) (w : ℕ) :=
  ((a.runChosen f w).seen e,a.steps w,a.arrived w)

def proceedWith (a : Turn F) (e : Stock.Engine F k δ) (f : Mem ℕ) (w : ℕ) (p : Bool) :=
  let r := a.runChosen f w
  p && keep ((r.charges e,r.within),(r.reversal e).live,a.arrived w)

def afterCall (a : Turn F) (e : Stock.Engine F k δ) (f : Mem ℕ) (w : ℕ) :=
  let r := a.runChosen f w
  if r.drop e then r.rearmed e else r

variable {p : Bool}

theorem proceed_iff :
    a.proceedWith e f w p = true ↔ p = true ∧ a.arrived w = true ∧
      ((a.runChosen f w).charges e).2.1 = false ∧
      (if (a.runChosen f w).drop e then
        0 < ((a.runChosen f w).reversal e).live ∧
        ((a.runChosen f w).within = true ∨ ((a.runChosen f w).charges e).2.2 = true)
       else (a.runChosen f w).within = true) := by
  cases z : ((a.runChosen f w).charges e).1 <;> simp [proceedWith,keep,drop,z,and_assoc]

theorem proceeding_idle (d : (a.runChosen f w).drop e = false) :
    a.proceedWith e f w p = ((a.runChosen f w).within && p) := by
  rw [Bool.eq_iff_iff,proceed_iff,ite_eq_right (by simp [d]),Bool.and_eq_true]
  constructor
  · exact fun h => ⟨h.2.2.2,h.1⟩
  rintro ⟨h,r⟩
  refine ⟨r,?_,charge_idle d,h⟩
  cases y : a.arrived w
  · exact Bool.noConfusion (h.symm.trans (chosen_expired y))
  rfl

end

end Turn

end Bound

end NR53.Branched.Rescan.Period
