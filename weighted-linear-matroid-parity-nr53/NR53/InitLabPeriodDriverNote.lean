import NR53.InitLabPeriodMotorReply

/-! The decision program consumes only the physical pre-exchange data. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
namespace Bound
open Phase Forest
namespace Turn
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ} {Q : I → ℕ}
  {δ : ℝ} {k K : ℕ} {e : Stock.Engine F k δ}
  {M j H N rank w c : I → ℕ} {f : I → Mem ℕ} {a : I → Turn F} {s : I → Motor.State}
  {p : I → Bool}

theorem fixed_retain :
    Fixed F (fun t : Bool × Mem Bool × Mem Bool => if t.1 then t.2.1 else t.2.2) :=
  Fixed.var.fst.branch Fixed.var.snd.fst Fixed.var.snd.snd

theorem paid_feedback (h : Motor.FitsFee (fun i => (s i).1) M T) :
    Paid F (fun i => ((a i).checkInput e (f i) (w i),s i))
      (fun i => (s i).permit ((a i).feedback e (f i) (w i)) (a i).scale) T := by
  have r := Paid.input (F:=F) (a:=fun i => ((a i).checkInput e (f i) (w i),s i)) (T:=T)
  have m := r.fst.fst.snd.fst
  have p := r.fst.fst.fst.snd.snd.fst.snd.snd
  have u := m.snd
  have v := (u.fst.pair (m.fst.snd.fst.snd.pair p.fst.snd)).thenFixed fixed_retain h.budget
  have y := r.fst.snd.fst.pair (r.fst.snd.snd.pair (u.snd.snd.pair v))
  have b := (p.snd.fst).congr (f:=fun i => (a i).scale) (fun i => scale_run _ _ _)
  exact (r.snd.pair (y.pair b)).seq (Motor.paid_permit h)

/-! Recover the same reply from the physical exchange result, including empty reversals. -/
theorem retain_issue (a : Turn F) (e : Stock.Engine F k δ) (go : Bool) :
    (if (a.charges e).1 then (a.laterIssue e go).2.2.2.2.2.1.2
      else a.params.2.2.1.2) = a.retain e := by
  cases d : a.drop e with
  | false =>
    change (if a.drop e then _ else _) = _
    rw [retain,d]; rfl
  | true =>
    have g : a.material e go = true := by simp [material,d]
    change (if a.drop e then _ else _) = _
    rw [retain,d,laterIssue,ite_eq_left g]; rfl

theorem paid_after (h : Motor.FitsFee (fun i => (s i).1) M T) :
    Paid F (fun i => (((a i).report e (f i) (w i) (p i),p i),s i))
      (fun i => ((s i).next ((a i).feedback e (f i) (w i))).raw) T := by
  have r := Paid.input (F:=F) (a:=fun i => (((a i).report e (f i) (w i) (p i),p i),s i)) (T:=T)
  have z := r.fst.fst
  have m := z.fst.fst.fst
  have p₀ := z.snd.snd.snd.fst.snd.snd.fst.snd
  have v := (m.fst.fst.pair
    (m.snd.snd.snd.snd.snd.fst.snd.pair p₀)).thenFixed fixed_retain h.budget
  let y := fun i => (a i).runChosen (f i) (w i)
  have t := v.congr (f:=fun i => (y i).retain e)
    (fun i => retain_issue (y i) e ((y i).within && p i))
  have b := z.fst.snd.fst.pair (z.fst.snd.snd.pair (m.fst.snd.snd.pair t))
  exact (r.snd.pair b).seq (Motor.paid_result h)

end Turn
end Bound

/-! Controller storage is attached to the same clock and mask as the physical period run. -/
section
open Front Phys Ordinary UpperFile Wedge Spin Spin.Deferred Recovery.Extract Substitute.Pool
open scoped Classical

section
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {Q : I → ℕ} {N u rank H d r m n : ℕ} {δ : ℝ}
namespace Bound
open Restitch
variable {k K N₀ j₀ : ℕ} {e : Stock.Engine F k δ} {X : Type}
namespace Turn
open Finset
variable {M t : ℕ} {x : ℕ → Turn F} {w j c : ℕ → ℕ} {v : ℕ → X}
  {f : ℕ → Mem ℕ} {p : ℕ → Bool}

structure Steered (e : Stock.Engine F k δ) (x : ℕ → Turn F) (s : ℕ → Motor.State)
    (f : ℕ → Mem ℕ) (c w : ℕ → ℕ) (p : ℕ → Bool) (N n : ℕ) : Prop where
  first : Motor.Size (s 0) (x 0).scale N
  slot : ∀ t ≤ n+1, (s t).feesAt = f t ∧ (s t).cutoff = c t
  test : ∀ t ≤ n, (s t).permit ((x t).feedback e (f t) (w t)) (x t).scale = p t
  save : ∀ t ≤ n, (s t).next ((x t).feedback e (f t) (w t)) = s (t+1)

theorem scale_after (a : Turn F) (e : Stock.Engine F k δ) (f : Mem ℕ) (w : ℕ) :
    (a.afterCall e f w).scale = a.scale := by
  dsimp only [afterCall]
  split <;> exact scale_run a f w

variable {s : ℕ → Motor.State}
theorem Steered.dimensions (u : Steered e x s f c w p N n)
    (r : ChosenTrace e x f c w p K M N j rank H n) (h : t ≤ n) :
    Motor.Size (s t) (x t).scale N := by
  induction t with
  | zero => exact u.first
  | succ t ih =>
    rw [← u.save t (Nat.le_of_lt h),r.next t h,scale_after]
    exact (ih (Nat.le_of_lt h)).next _

theorem Steered.stored (u : Steered e x s f c w p N n) (h : t ≤ n) :
    ((s t).next ((x t).feedback e (f t) (w t))).raw =
      (f (t+1),c (t+1),s (t+1)) := by
  obtain ⟨a,b⟩ := u.slot _ (Nat.succ_le_succ h)
  rw [u.save t h,Motor.State.raw,a,b]

end Turn
end Bound
end

/-! Charge the decisions and bookkeeping at their actual calls. -/
section
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {Q : I → ℕ} {δ : ℝ}
namespace Bound
open Restitch
variable {k K N₀ j₀ : ℕ} {e : Stock.Engine F k δ} {X : Type}
namespace Turn
open Finset
variable {x : I → ℕ → Turn F} {w j c : I → ℕ → ℕ} {f : I → ℕ → Mem ℕ} {s : I → ℕ → Motor.State}
  {M N n rank H : I → ℕ}
variable {p : I → ℕ → Bool}

theorem controlled (h : 0 < δ)
    (r : ∀ i, ChosenTrace e (x i) (f i) (c i) (w i) (p i) K (M i) (N i) (j i) (rank i) (H i) (n i))
    (z : ∀ i, Steered e (x i) (s i) (f i) (c i) (w i) (p i) (N i) (n i)) :
    Decides e x f w p s M j n ∧ Adjusts e x f c w p s M j n := by
  let y := fun t : Repetition.Calls n => x t.1 t.2.val
  let b := fun t : Repetition.Calls n => s t.1 t.2.val
  let g := fun t : Repetition.Calls n => f t.1 t.2.val
  let l := fun t : Repetition.Calls n => w t.1 t.2.val
  let v := fun t : Repetition.Calls n => p t.1 t.2.val
  have k (t : Repetition.Calls n) := Nat.le_of_lt_succ t.2.isLt
  have q := fitting (s:=b) (a:=y) (f:=g) (w:=l) (c:=fun t => c t.1 t.2.val)
    (j:=fun t => j t.1 t.2.val) (N:=fun t => N t.1) (M:=fun t => M t.1)
    (rank:=fun t => rank t.1) (H:=fun t => H t.1)
    h (fun t => (r t.1).ready t.2.val (k t))
      (fun t => (z t.1).dimensions (r t.1) (k t))
  constructor
  · exact ((paid_feedback (a:=y) (f:=g) (w:=l) (e:=e) q).congr
      (fun t => (z t.1).test _ (k t))).paced (fun t => logFactor (M t.1))
  exact ((paid_after (a:=y) (f:=g) (w:=l) (p:=v) (e:=e) q).congr
    (fun t => (z t.1).stored (k t))).paced (fun t => logFactor (M t.1))

/-! Read the initial state and build the precise inputs of the first step. -/
theorem start_control (h : 0 < δ)
    (r : ∀ i, ChosenTrace e (x i) (f i) (c i) (w i) (p i) K (M i) (N i) (j i) (rank i) (H i) (n i))
    (z : ∀ i, Steered e (x i) (s i) (f i) (c i) (w i) (p i) (N i) (n i)) :
    Paced F (fun i => ((x i 0).source,s i 0))
      (fun i => ((x i 0).motionInput (f i 0) (c i 0),s i 0))
      (fun i => visitTotal (x i) (f i) (w i) k δ (M i) (j i) (n i))
      (fun i => logFactor (M i)) := by
  have q := fitting (s:=fun i => s i 0) (a:=fun i => x i 0)
    (f:=fun i => f i 0) (w:=fun i => w i 0) (c:=fun i => c i 0)
    (j:=fun i => j i 0) (N:=N) (M:=M) (rank:=rank) (H:=H)
    h (fun i => (r i).ready 0 (Nat.zero_le _)) (fun i => (z i).first)
  have p₀ := Paid.input (F:=F) (a:=fun i => ((x i 0).source,s i 0))
    (T:=fun i => (x i 0).visitCost (f i 0) k δ (w i 0) (M i) (j i 0))
  have y := p₀.snd.seq (Motor.paid_raw q)
  refine ((((((p₀.fst.pair y.fst).pair y.snd.fst).pair p₀.snd).congr
    (f:=fun i => ((x i 0).motionInput (f i 0) (c i 0),s i 0)) ?_).mono ?_).paced _)
  · intro i
    obtain ⟨d,l⟩ := (z i).slot _ (Nat.zero_le _)
    rw [← d,← l]; rfl
  · intro i
    have h₀ (t) (k : t ≤ n i) := ((r i).ready t k).funds h
    have d := Repetition.initial_le (c:=0) h₀
    simpa only [visitTotal,Repetition.fee,Nat.cast_zero,zero_add] using d

/-! A single deterministic execution selects, prices, tests and repeats until the physical exit. -/
theorem driven (h : 0 < δ) (u : δ ≤ 1/2)
    (r : ∀ i, ChosenTrace e (x i) (f i) (c i) (w i) (p i) K (M i) (N i) (j i) (rank i) (H i) (n i))
    (z : ∀ i, Steered e (x i) (s i) (f i) (c i) (w i) (p i) (N i) (n i)) :
    Paced F (fun i => ((x i 0).source,s i 0))
      (fun i => (x i (n i)).selectedStop e (f i (n i)) (w i (n i)) (p i (n i))
        (f i (n i+1)) (c i (n i+1)) (s i (n i+1)))
      (fun i => visitTotal (x i) (f i) (w i) k δ (M i) (j i) (n i))
      (fun i => logFactor (M i)) := by
  obtain ⟨a,b⟩ := controlled h r z
  exact (start_control h r z).seq (selected h u r a b)

end Turn
end Bound
end

end

/-! An index describes all mathematical witnesses at a call. The code reads only the source and the stored numerical state. -/
namespace Bound
open Phase Forest
namespace Turn
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ} {Q : I → ℕ}
  {δ : ℝ} {k K : ℕ} {e : Stock.Engine F k δ}
  {M j H N rank n t : ℕ} {ι : Type*}

section

structure Driver (F : Type) (ι : Type*) where
  x : ι → Turn F
  state : ι → Motor.State
  width : ι → ℕ
  j : ι → ℕ

namespace Driver
variable (D : Driver F ι)

def fee (i : ι) := (D.state i).feesAt
def cut (i : ι) := (D.state i).cutoff
def reachedTurn (i : ι) := (D.x i).runChosen (D.fee i) (D.width i)
def reply (e : Stock.Engine F k δ) (i : ι) :=
  (D.x i).feedback e (D.fee i) (D.width i)
def permit (e : Stock.Engine F k δ) (i : ι) :=
  (D.state i).permit (D.reply e i) (D.x i).scale
def go (e : Stock.Engine F k δ) (i : ι) :=
  (D.x i).proceedWith e (D.fee i) (D.width i) (D.permit e i)
def saved (e : Stock.Engine F k δ) (i : ι) :=
  (D.state i).next (D.reply e i)
def entrance (i : ι) := ((D.x i).source,D.state i)
def ending (e : Stock.Engine F k δ) (i : ι) :=
  (D.x i).selectedStop e (D.fee i) (D.width i) (D.permit e i)
    (D.saved e i).feesAt (D.saved e i).cutoff (D.saved e i)

structure Next (e : Stock.Engine F k δ) (i z : ι) : Prop where
  turn : D.x z = (D.x i).afterCall e (D.fee i) (D.width i)
  state : D.saved e i = D.state z
  progress : (D.x i).steps (D.width i) = 0 → (D.reachedTurn i).drop e = false → 0 < D.width z

structure Sound (e : Stock.Engine F k δ) (K M N rank H : ℕ) (Link : ι → ι → Prop) : Prop where
  size : ∀ i, Motor.Size (D.state i) (D.x i).scale N
  ready : ∀ i, Checkpoint e (D.x i) K M N (D.j i) rank H (D.fee i) (D.cut i) (D.width i)
  later : ∀ i, D.go e i = true → ∃ z, D.Next e i z ∧ Link i z

end Driver

end

/-! The call rank decreases until the first stop. -/
namespace Driver
variable {D : Driver F ι} {Link : ι → ι → Prop} {a : ℕ → ι} {i j' : ι}

structure Journey (D : Driver F ι) (e : Stock.Engine F k δ) (K M N rank H : ℕ)
    (Link : ι → ι → Prop) (a : ℕ → ι) (n : ℕ) : Prop where
  start : Motor.Size (D.state (a 0)) (D.x (a 0)).scale N
  trace : ChosenTrace e (D.x ∘ a) (D.fee ∘ a) (D.cut ∘ a)
    (D.width ∘ a) (D.permit e ∘ a) K M N (D.j ∘ a) rank H n
  step : ∀ t < n, D.Next e (a t) (a (t+1))
  link : ∀ t < n, Link (a t) (a (t+1))

def rankAt (D : Driver F ι) (i : ι) := (D.x i).countCalls (D.width i)

theorem Next.less (r : D.Next e i j') (p : D.go e i = true) :
    D.rankAt j' < D.rankAt i := by
  rw [rankAt,rankAt,r.turn]
  exact calls_advance p r.progress

theorem first_stop (D : Driver F ι) (e : Stock.Engine F k δ)
    (a : ℕ → ι) (d : ∀ t, D.go e (a t) = true → D.Next e (a t) (a (t+1))) :
    ∃ n, D.go e (a n) = false ∧ ∀ t < n, D.go e (a t) = true := by
  have ex : ∃ n, D.go e (a n) = false := by
    by_contra! z
    have r (t) : D.rankAt (a t) + t ≤ D.rankAt (a 0) := by
      induction t with
      | zero => simp
      | succ t ih =>
        have p : D.go e (a t) = true := Bool.eq_true_of_not_eq_false (z t)
        have := (d t p).less p
        omega
    have := r (D.rankAt (a 0)+1)
    omega
  exact ⟨Nat.find ex,Nat.find_spec ex,fun _ h =>
    Bool.eq_true_of_not_eq_false (Nat.find_min ex h)⟩

/-! Build the complete execution through the first stopping call without an assumed duration. -/
theorem Sound.run (s : D.Sound e K M N rank H Link) (o : ι) :
    ∃ a : ℕ → ι, ∃ n, a 0 = o ∧ D.Journey e K M N rank H Link a n := by
  classical
  let advance (i : ι) := if u : D.go e i = true then Classical.choose (s.later i u) else i
  let a (t : ℕ) := Nat.rec (motive:=fun _ => ι) o (fun _ i => advance i) t
  have d (t) (u : D.go e (a t) = true) :
      D.Next e (a t) (a (t+1)) ∧ Link (a t) (a (t+1)) := by
    change D.Next e (a t) (advance (a t)) ∧ Link (a t) (advance (a t))
    simp only [advance,dite_eq_left u]
    exact Classical.choose_spec (s.later _ u)
  obtain ⟨n,r,q⟩ := first_stop D e a (fun t u => (d t u).1)
  have b := fun t h => d t (q t h)
  refine ⟨a,n,rfl,s.size _,?_,fun t u => (b t u).1,fun t u => (b t u).2⟩
  refine ⟨fun t _ => s.ready _,fun t u => (b t u).1.turn,?_,fun t u => (b t u).1.progress⟩
  intro t h
  change D.go e (a t) = decide (t < n)
  rcases h.eq_or_lt with rfl|l
  · simpa using r
  simp [q _ l,l]

/-! At the last call store the resulting numerical state without requiring another valid call. -/
def note (D : Driver F ι) (e : Stock.Engine F k δ) (a : ℕ → ι) (n t : ℕ) :=
  if t ≤ n then D.state (a t) else D.saved e (a n)

def fees (D : Driver F ι) (e : Stock.Engine F k δ) (a : ℕ → ι) (n t : ℕ) :=
  (D.note e a n t).feesAt

def cuts (D : Driver F ι) (e : Stock.Engine F k δ) (a : ℕ → ι) (n t : ℕ) :=
  (D.note e a n t).cutoff

theorem note_at (h : t ≤ n) : D.note e a n t = D.state (a t) := ite_eq_left h

theorem fees_at (h : t ≤ n) : D.fees e a n t = D.fee (a t) := by
  rw [fees,note_at h]; rfl

theorem cuts_at (h : t ≤ n) : D.cuts e a n t = D.cut (a t) := by
  rw [cuts,note_at h]; rfl

theorem note_end : D.note e a n (n+1) = D.saved e (a n) :=
  ite_eq_right (by omega)

theorem Journey.steered (z : D.Journey e K M N rank H Link a n) :
    Steered e (D.x ∘ a) (D.note e a n) (D.fees e a n) (D.cuts e a n)
      (D.width ∘ a) (D.permit e ∘ a) N n := by
  refine ⟨?_,fun _ _ => ⟨rfl,rfl⟩,?_,?_⟩
  · rw [note_at (Nat.zero_le _)]
    exact z.start
  · intro t h
    rw [note_at h,fees_at h]
    rfl
  intro t h
  rw [note_at h,fees_at h]
  rcases h.eq_or_lt with rfl|l
  · rw [note_end]; rfl
  rw [note_at l]
  exact (z.step t l).state

end Driver

end Turn
end Bound

end NR53.Branched.Rescan.Period
