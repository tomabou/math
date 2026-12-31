import NR53.InitLabPeriodChosenTrace
import NR53.InitLabPeriodRepeatPrice
import NR53.InitLabPeriodRepeatLoop
import NR53.InitLabPeriodMotorOutcome

/-! When a release is needed, pay for the actual reversal. Otherwise retain the current prices and do no extra movement. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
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

section
variable {a : Turn F} {x : I → Turn F}
  {M j H₀ N₁ R₀ : I → ℕ}
variable {w z i : ℕ}
variable {f : Mem ℕ} {cut : ℕ} {c : I → ℕ} {fee : I → Mem ℕ}

set_option maxHeartbeats 1300000 in
theorem paid_later (e : Stock.Engine F k δ) (h : 0 < δ) (u : δ ≤ 1/2)
    (x : I → Turn F) (M N j : I → ℕ) (advance : I → Bool)
    (g : ∀ i, Charged e (x i) K (M i) (N i) (j i) (R₀ i) (H₀ i)) :
    Paced F (fun i => ((x i).seen e,advance i)) (fun i => (x i).laterIssue e (advance i))
      (fun i => (x i).cost k δ (M i) (j i)) (fun i => logFactor (M i)) := by
  let W := fun i => (x i).cost k δ (M i) (j i)
  let Q := fun i => logFactor (M i)
  have b : Budget W := fun i => (g i).search.funds h
  have v := Paced.input (F:=F) (a:=fun i => ((x i).seen e,advance i)) (T:=W) (Q:=Q)
  let f : {i // (x i).material e (advance i) = true} → I := Subtype.val
  let l : {i // (x i).material e (advance i) = false} → I := Subtype.val
  have y := Reversal.search_cost (r₀:=R₀ ∘ f) (h₀:=H₀ ∘ f) (N₀:=N ∘ f) (M₀:=M ∘ f)
    (fun i => (x (f i)).reversal e) h u (fun i => (g (f i)).valid)
    (request ∘ x ∘ f) (j ∘ f) (fun i => (g (f i)).space)
    (fun i => (g (f i)).price)
  have r := v.fst.fst.pull l
  have n := (r.fst.pair
    (r.snd.snd.snd.pair r.snd.snd.fst.snd.snd.fst)).thenFixed fixed_park (fun i => b (l i))
  have g₁ : Fixed F (fun v : Bool × Bool => if v.2 then v.1 else true) :=
    Fixed.var.snd.branch Fixed.var.fst (.bit true)
  have g₂ := (v.fst.snd.fst.snd.fst.pair v.snd).thenFixed g₁ b
  have s := Paced.choose (t:=fun i => (x i).material e (advance i))
    (b:=fun i => ((x i).reversal e).result)
    (d:=fun i => park (x i).kit.render
      (x i).book (x i).params.2.2.1) b g₂ ((v.fst.snd.pull f).seq y)
    n
  exact v.fst.snd.fst.snd.pair (v.snd.pair s)

/-! Run a selected segment, issue its search, apply the outside rule and expose the corresponding header. -/
theorem arrived_search (h : 0 < δ)
    (x : I → Turn F) (fee : I → Mem ℕ) (c w M N j : I → ℕ)
    (g : ∀ i, Checkpoint e (x i) K (M i) (N i) (j i) (R₀ i) (H₀ i) (fee i) (c i) (w i))
    (v : I → X) :
    Paced F (fun i => ((x i).motionInput (fee i) (c i),v i))
      (fun i => ((x i).checkInput e (fee i) (w i),v i))
      (fun i => (x i).visitCost (fee i) k δ (w i) (M i) (j i)) (fun i => logFactor (M i)) := by
  let U := fun i => (x i).visitCost (fee i) k δ (w i) (M i) (j i)
  let Q := fun i => logFactor (M i)
  have z := Paced.input (F:=F) (a:=fun i => ((x i).motionInput (fee i) (c i),v i)) (T:=U) (Q:=Q)
  have b := (paid_chosen x fee c w N (fun i => (g i).motion)).mono
    (U:=U) (fun i => (g i).movement_le h)
  have r := (z.fst.thenPaid b).pair z.snd
  have l := Paced.input (F:=F) (a:=fun i => ((x i).reached (fee i) (w i),v i)) (T:=U) (Q:=Q)
  have t := paid_seen e h (fun i => (x i).runChosen (fee i) (w i)) (fun i => (g i).check.search) Q
  exact r.seq (((l.fst.fst.seq t).pair l.fst.snd).pair l.snd)

set_option maxHeartbeats 1300000 in
theorem report_paid (h : 0 < δ) (u : δ ≤ 1/2)
    (x : I → Turn F) (fee : I → Mem ℕ) (c w M N j : I → ℕ) (p : I → Bool)
    (g : ∀ i, Checkpoint e (x i) K (M i) (N i) (j i) (R₀ i) (H₀ i) (fee i) (c i) (w i))
    (v : I → X)
    (permit : Paced F (fun i => ((x i).checkInput e (fee i) (w i),v i)) p
      (fun i => (x i).visitCost (fee i) k δ (w i) (M i) (j i)) (fun i => logFactor (M i))) :
    Paced F (fun i => ((x i).motionInput (fee i) (c i),v i))
      (fun i => (((x i).report e (fee i) (w i) (p i),p i),v i))
      (fun i => (x i).visitCost (fee i) k δ (w i) (M i) (j i)) (fun i => logFactor (M i)) := by
  let U := fun i => (x i).visitCost (fee i) k δ (w i) (M i) (j i)
  let Q := fun i => logFactor (M i)
  let y := fun i => (x i).runChosen (fee i) (w i)
  let tests := fun i => ((x i).checkInput e (fee i) (w i),v i)
  let saved := fun i => (tests i,p i)
  let go := fun i => (y i).within && p i
  have b : Budget U := fun i => (g i).funds h
  have q := (arrived_search h x fee c w M N j g v).seq
    ((Paced.input (F:=F) (a:=tests)).pair permit)
  have z := Paced.input (F:=F) (a:=saved) (T:=U) (Q:=Q)
  have f := z.fst.fst.fst
  have t := f.seq (clock y e b Q)
  have both : Fixed F (fun d : Bool × Bool => d.1 && d.2) :=
    Fixed.var.fst.both Fixed.var.snd
  have d := (t.pair z.snd).thenFixed both b
  have r := (f.pair d).seq (paid_later e h u y M N j go (fun i => (g i).check))
  have l := Paced.input (F:=F) (a:=fun i => ((y i).laterIssue e (go i),saved i)) (T:=U) (Q:=Q)
  have a := l.fst
  have k := l.snd.fst.fst
  have m := k.fst.fst
  have c := a.snd.snd
  have par := m.snd.snd.fst
  have w₁ := par.fst.pair (par.snd.fst.pair (c.snd.snd.snd.fst.pair par.snd.snd.snd))
  have ahead := a.pair (c.fst.pair (m.snd.fst.pair (w₁.pair c.snd.fst)))
  exact (q.seq (r.pair z)).seq ((((ahead.pair k.snd).pair m).pair l.snd.snd).pair l.snd.fst.snd)

/-! Combine the decision and update programs with a single search pass. The live buffer is preserved on exit. -/
abbrev Buffer (F X : Type) := Source F × X

def accept (h : Proposal F × Bool) (f : Mem ℕ) (cut : ℕ) (v : X) :=
  (h.2 && classify h.1,(((h.1.1.1.2,f),cut),v),h)

theorem fixed_accept :
    Fixed F (fun y : (Proposal F × Bool) × Mem ℕ × ℕ × X =>
      accept y.1 y.2.1 y.2.2.1 y.2.2.2) := by
  have u := Fixed.var (F:=F) (X:=(Proposal F × Bool) × Mem ℕ × ℕ × X)
  have m := (u.fst.fst.fst.fst.snd.pair u.snd.fst).pair u.snd.snd.fst
  exact (u.fst.snd.both (u.fst.fst.seq fixed_classify)).pair
    ((m.pair u.snd.snd.snd).pair u.fst)

def dispatchFuel (y : Buffer F X) :=
  let z := y.1.1.1.2
  2*(z.1.1.1 + z.2.1.2.2.2.1^2)+1

theorem fixed_dispatch :
    Fixed F (dispatchFuel (F:=F) (X:=X)) := by
  have z := (Fixed.var (F:=F) (X:=Buffer F X)).fst.fst.fst.snd
  have u := z.snd.fst.snd.snd.snd.fst
  exact (((Fixed.num 2).times (z.fst.fst.fst.inc (u.times u))).inc (.num 1)).congr
    (fun a => by simp [dispatchFuel,pow_two])

theorem accept_paid (h : 0 < δ) (u : δ ≤ 1/2)
    (x : I → Turn F) (fee : I → Mem ℕ) (c w M N j : I → ℕ) (p : I → Bool)
    (g : ∀ i, Checkpoint e (x i) K (M i) (N i) (j i) (R₀ i) (H₀ i) (fee i) (c i) (w i))
    (v : I → X)
    {f' : I → Mem ℕ} {c' : I → ℕ} {v' : I → X}
    (permit : Paced F (fun i => ((x i).checkInput e (fee i) (w i),v i)) p
      (fun i => (x i).visitCost (fee i) k δ (w i) (M i) (j i)) (fun i => logFactor (M i)))
    (update : Paced F (fun i => (((x i).report e (fee i) (w i) (p i),p i),v i))
      (fun i => (f' i,c' i,v' i))
      (fun i => (x i).visitCost (fee i) k δ (w i) (M i) (j i)) (fun i => logFactor (M i))) :
    Paced F (fun i => ((x i).motionInput (fee i) (c i),v i))
      (fun i => accept ((x i).report e (fee i) (w i) (p i),p i) (f' i) (c' i) (v' i))
      (fun i => (x i).visitCost (fee i) k δ (w i) (M i) (j i)) (fun i => logFactor (M i)) :=
  (report_paid h u x fee c w M N j p g v permit).seq
    ((Paced.input.fst.pair update).thenFixed fixed_accept (fun i => (g i).funds h))

end

/-! Logical indexing for the outer repetition, including its final update. -/
section
open Finset
variable {M t : ℕ} {x : ℕ → Turn F} {w j c : ℕ → ℕ} {v : ℕ → X}
  {f : ℕ → Mem ℕ} {p : ℕ → Bool}

def selectedState (e : Stock.Engine F k δ) (x : ℕ → Turn F)
    (f : ℕ → Mem ℕ) (c w : ℕ → ℕ) (p : ℕ → Bool) (v : ℕ → X) (n t : ℕ) : Buffer F X :=
  let head := if t ≤ n then (x t).source else ((x n).report e (f n) (w n) (p n)).1.1.2
  (((head,f t),c t),v t)

def selectedStop (a : Turn F) (e : Stock.Engine F k δ)
    (f : Mem ℕ) (w : ℕ) (p : Bool) (f' : Mem ℕ) (c' : ℕ) (v : X) :=
  ((a.report e f w p,p),f',c',v)

theorem selected_at (h : t ≤ n) :
    selectedState e x f c w p v n t = ((x t).motionInput (f t) (c t),v t) := by
  simp [selectedState,h,motionInput]

theorem ChosenTrace.response (s : ChosenTrace e x f c w p K M N j rank H n)
    (h : t ≤ n) :
    accept ((x t).report e (f t) (w t) (p t),p t) (f (t+1)) (c (t+1)) (v (t+1)) =
      (decide (t<n),selectedState e x f c w p v n (t+1),
        (x t).report e (f t) (w t) (p t),p t) := by
  rw [accept,classify_report,s.stop t h]
  rcases h.eq_or_lt with rfl|b
  · simp [selectedState]
  rw [selected_at b,s.next t b,proceeding_source (s.active b)]
  rfl

end

/-! A consumed singleton or an elapsed clock pays for an internal request. The extra bit covers a stationary entrance to a positive-width request. -/
section
variable {a : Turn F} {x : I → Turn F}
  {M j H₀ N₁ R₀ : I → ℕ}
variable {w z i : ℕ}
variable {f : Mem ℕ} {cut : ℕ} {c : I → ℕ} {fee : I → Mem ℕ}
variable {p : Bool}

def countCalls (a : Turn F) (w : ℕ) := 2*a.potential + if w = 0 then 1 else 0

theorem chosen_potential (a : Turn F) (f : Mem ℕ) (w : ℕ) :
    (a.runChosen f w).potential =
      a.unsettled + (a.scale^2 - (a.kit.tick + 2*a.steps w)) := by
  have p : (a.runChosen f w).unsettled = a.unsettled :=
    congrArg (fun t : Settings × ProgramParams × Ledger.Log F =>
      (chosen t.1.1.1 t.2.1.2.2.1.2).card) (a.kept_chosen f (a.steps w)).2
  rw [potential,p,scale_run,spent_time]

theorem calls_advance (g : a.proceedWith e f w p = true)
    (next : a.steps w = 0 → (a.runChosen f w).drop e = false → 0 < z) :
    (a.afterCall e f w).countCalls z < a.countCalls w := by
  have b := chosen_potential a f w
  have h := (reaches_end (proceed_iff.mp g).2.1).1
  have y : (a.runChosen f w).potential ≤ a.potential := by rw [b,potential]; omega
  change (if (a.runChosen f w).drop e then (a.runChosen f w).rearmed e else
    a.runChosen f w).countCalls z < _
  split
  next d =>
    unfold countCalls
    have l := lt_of_lt_of_le (potential_drop d) y
    split_ifs <;> omega
  next d =>
    have q : (a.runChosen f w).drop e = false := Bool.eq_false_iff.mpr d
    unfold countCalls
    by_cases l : w = 0
    · have n := next (h.trans l) q
      rw [ite_eq_right n.ne',ite_eq_left l]
      omega
    have r : (a.runChosen f w).potential < a.potential := by
      rw [b,potential,h]
      unfold steps at h
      omega
    split_ifs <;> omega

end

/-! The public loop bound uses only the initial row count and period clock. -/
section
open Finset
variable {M t : ℕ} {x : ℕ → Turn F} {w j c : ℕ → ℕ} {v : ℕ → X}
  {f : ℕ → Mem ℕ} {p : ℕ → Bool}
variable (s : ChosenTrace e x f c w p K M N j rank H n)

include s

theorem ChosenTrace.progress_at (h : t ≤ n) :
    (x t).countCalls (w t) + t ≤ (x 0).countCalls (w 0) := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    have y := ih (Nat.le_of_succ_le h)
    have b := calls_advance (s.active h) (s.progress t h)
    rw [s.next t h]
    omega

theorem ChosenTrace.capacity : n ≤ 2*(x 0).cap + 1 := by
  have h := Nat.le_of_add_left_le (s.progress_at (t:=n) le_rfl)
  have p := potential_le (x 0)
  unfold countCalls at h
  split at h <;> omega

end

end Turn
end Bound
end

/-! Controller decisions and updates run on the same trace as the price and selection programs. -/
section
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {Q : I → ℕ} {δ : ℝ}
namespace Bound
open Restitch
variable {k K N₀ j₀ : ℕ} {e : Stock.Engine F k δ} {X : Type}
namespace Turn
open Finset
variable {x : I → ℕ → Turn F} {w j c : I → ℕ → ℕ} {f : I → ℕ → Mem ℕ} {v : I → ℕ → X}
  {M N n rank H : I → ℕ}
variable {p : I → ℕ → Bool}

def Decides (e : Stock.Engine F k δ) (x : I → ℕ → Turn F) (f : I → ℕ → Mem ℕ) (w : I → ℕ → ℕ)
    (p : I → ℕ → Bool) (v : I → ℕ → X) (M : I → ℕ) (j : I → ℕ → ℕ) (n : I → ℕ) :=
  Paced F
    (fun t : Repetition.Calls n =>
      ((x t.1 t.2.val).checkInput e (f t.1 t.2.val) (w t.1 t.2.val),v t.1 t.2.val))
    (fun t => p t.1 t.2.val)
    (fun t => (x t.1 t.2.val).visitCost (f t.1 t.2.val) k δ (w t.1 t.2.val) (M t.1) (j t.1 t.2.val))
    (fun t => logFactor (M t.1))

def Adjusts (e : Stock.Engine F k δ) (x : I → ℕ → Turn F) (f : I → ℕ → Mem ℕ) (c w : I → ℕ → ℕ)
    (p : I → ℕ → Bool) (v : I → ℕ → X) (M : I → ℕ) (j : I → ℕ → ℕ) (n : I → ℕ) :=
  Paced F
    (fun t : Repetition.Calls n =>
      (((x t.1 t.2.val).report e (f t.1 t.2.val) (w t.1 t.2.val) (p t.1 t.2.val),p t.1 t.2.val),v t.1 t.2.val))
    (fun t => (f t.1 (t.2.val+1),c t.1 (t.2.val+1),v t.1 (t.2.val+1)))
    (fun t => (x t.1 t.2.val).visitCost (f t.1 t.2.val) k δ (w t.1 t.2.val) (M t.1) (j t.1 t.2.val))
    (fun t => logFactor (M t.1))

theorem selected_priced (h : 0 < δ) (u : δ ≤ 1/2)
    (s : ∀ i, ChosenTrace e (x i) (f i) (c i) (w i) (p i) K (M i) (N i) (j i) (rank i) (H i) (n i))
    (f₁ : Decides e x f w p v M j n) (g : Adjusts e x f c w p v M j n) :
    Repetition.Priced F
      (fun i => selectedState e (x i) (f i) (c i) (w i) (p i) (v i) (n i))
      (fun i t => ((x i t).report e (f i t) (w i t) (p i t),p i t)) n
      (fun i t => (x i t).visitCost (f i t) k δ (w i t) (M i) (j i t))
      (fun i => logFactor (M i)) := by
  let a := fun t : Repetition.Calls n => x t.1 t.2.val
  let b := fun t : Repetition.Calls n => w t.1 t.2.val
  have y (t : Repetition.Calls n) : t.2.val ≤ n t.1 := Nat.le_of_lt_succ t.2.isLt
  have hg := fun t : Repetition.Calls n => (s t.1).ready t.2.val (y t)
  have r := accept_paid h u a (fun t => f t.1 t.2.val) (fun t => c t.1 t.2.val) b (fun t => M t.1) (fun t => N t.1) (fun t => j t.1 t.2.val)
    (fun t => p t.1 t.2.val) hg (fun t => v t.1 t.2.val) (f':=fun t => f t.1 (t.2.val+1)) (c':=fun t => c t.1 (t.2.val+1))
    (v':=fun t => v t.1 (t.2.val+1)) f₁ g
  unfold Repetition.Priced
  have p := Paced.input (F:=F)
    (a:=fun t : Repetition.Calls n => selectedState e (x t.1) (f t.1) (c t.1) (w t.1) (p t.1) (v t.1) (n t.1) t.2.val)
    (T:=fun t => (a t).visitCost (f t.1 t.2.val) k δ (b t) (M t.1) (j t.1 t.2.val))
    (Q:=fun t => logFactor (M t.1))
  exact ((p.congr (fun t => selected_at (y t))).seq r).congr
    (fun t => (s t.1).response (y t))

/-! The full selected run uses the sum of the prices of the visits through the final exchange. -/
theorem selected (h : 0 < δ) (u : δ ≤ 1/2)
    (s : ∀ i, ChosenTrace e (x i) (f i) (c i) (w i) (p i) K (M i) (N i) (j i) (rank i) (H i) (n i))
    (f₁ : Decides e x f w p v M j n) (g : Adjusts e x f c w p v M j n) :
    Paced F (fun i => ((x i 0).motionInput (f i 0) (c i 0),v i 0))
      (fun i => (x i (n i)).selectedStop e (f i (n i)) (w i (n i)) (p i (n i)) (f i (n i+1)) (c i (n i+1)) (v i (n i+1)))
      (fun i => visitTotal (x i) (f i) (w i) k δ (M i) (j i) (n i))
      (fun i => logFactor (M i)) := by
  let U := fun i t => (x i t).visitCost (f i t) k δ (w i t) (M i) (j i t)
  let B := fun i => 2*(x i 0).cap+1
  let A := fun i => selectedState e (x i) (f i) (c i) (w i) (p i) (v i) (n i) 0
  let C := fun i => Repetition.fee (n i) (B i) (U i)
  let Q := fun i => logFactor (M i)
  have r : ∀ i t, t ≤ n i → 1 ≤ U i t := fun i t z => ((s i).ready t z).funds h
  have low (i) : U i 0 ≤ C i := Repetition.initial_le (r i)
  have b : Budget C := fun i => (r i _ (Nat.zero_le _)).trans (low i)
  have a : Paced F A B C Q := ((fixed_dispatch.paid A b).paced Q).congr
    (fun i => by rw [show A i = _ from selected_at (Nat.zero_le (n i))];rfl)
  have m := (selected_priced h u s f₁ g).loop r (fun i => (s i).capacity) a

  have p₀ := Paced.input (F:=F) (T:=C) (Q:=Q)
    (a:=fun i => ((x i 0).motionInput (f i 0) (c i 0),v i 0))
  have l := (p₀.congr (d:=A) (fun i => (selected_at (Nat.zero_le (n i))).symm)).seq m
  have z := Paced.input (F:=F) (T:=C) (Q:=Q)
    (a:=fun i => (selectedState e (x i) (f i) (c i) (w i) (p i) (v i) (n i) (n i+1),(x i (n i)).report e (f i (n i)) (w i (n i)) (p i (n i)),p i (n i)))
  refine (l.seq (z.snd.pair (z.fst.fst.fst.snd.pair (z.fst.fst.snd.pair z.fst.snd)))).grow 4 ?_
  intro i
  have d := Repetition.initial_le (c:=0) (r i)
  have y : ((x i 0).cap:ℝ) ≤ U i 0 := ((s i).ready 0 (Nat.zero_le _)).cap_le h
  have t := y.trans d
  have w₀ := (r i 0 (Nat.zero_le _)).trans d
  simp only [Repetition.fee,Nat.cast_zero,zero_add] at t w₀
  change (↑(2*(x i 0).cap+1:ℕ):ℝ) + (∑ t ∈ range (n i+1), U i t) ≤
    ((4:ℕ):ℝ) * (∑ t ∈ range (n i+1), U i t)
  push_cast
  linarith

end Turn
end Bound
end

end

/-! Keep the live mask after a successful proposal and the old mask after an idle call. -/
namespace Bound
open Phase Forest
namespace Turn
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ} {Q : I → ℕ}
  {δ : ℝ} {k K : ℕ} {e : Stock.Engine F k δ}
  {M j H N rank w c : I → ℕ} {f : I → Mem ℕ} {a : I → Turn F} {s : I → Motor.State}
  {p : I → Bool}

def retain (a : Turn F) (e : Stock.Engine F k δ) :=
  if a.drop e then (a.reversal e).answer.2 else a.params.2.2.1.2

def feedback (a : Turn F) (e : Stock.Engine F k δ) (f : Mem ℕ) (w : ℕ) : Motor.Reply :=
  let r := a.runChosen f w
  (a.steps w,a.arrived w,(r.charges e).2.2,r.retain e)

theorem fitting (h : 0 < δ)
    (v : ∀ i, Checkpoint e (a i) K (M i) (N i) (j i) (rank i) (H i) (f i) (c i) (w i))
    (u : ∀ i, Motor.Size (s i) (a i).scale (N i)) :
    Motor.FitsFee (fun i => (s i).1) (fun i => Motor.degree (s i))
      (fun i => (a i).visitCost (f i) k δ (w i) (M i) (j i)) := by
  refine ⟨⟨fun i => Nat.succ_pos _,?_⟩,?_,?_,?_⟩
  · intro i
    rw [← Nat.cast_mul]
    exact (Nat.cast_le.mpr ((u i).area (v i).motion.positive (v i).check.space)).trans
      ((v i).floor h)
  · intro i
    change (s i).rows < 2*(s i).rows+1
    omega
  · intro i
    exact Nat.lt_succ_of_le (u i).edge
  exact fun i => (u i).fees (v i).motion.positive (v i).check.space ((v i).floor h)

end Turn
end Bound

end NR53.Branched.Rescan.Period
