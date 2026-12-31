import NR53.TieLabGuardLabels

/-! Keep a full dictionary as a witness of the projected execution. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Outer.Guard
open Finset Snapshot Phase Packing Substitute.Pool Ordinary
open NR53.Interval NR53.Interval.Restarting
open Recovery.Extract Renew Restitch Repair.Actual
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {k : ℕ} {δ : ℝ} {d : Reader F} {r p h u t : ℕ}
  {a : Settings} {s y : State F}
  {A : Mat F a.1.1 a.1.2} {w : Fin a.1.2 → ℤ} {L : Prices a.1.1 h}
  {c : Fin a.1.2 → ℤ} {n N j : ℕ} {issuer : Phys.Uncut.Issuer F}
  {solver : Sparse.Input F → Sparse.Stage F}
  {b f : NR53.Counts} {z : Slim.Start F}
variable {x y₀ : Cell F}
  {B : ℕ} {A₀ : Mat F a.1.1 a.1.2}
  {q : Call F} {E : ℕ}

structure Model (a : Settings) (A : Mat F a.1.1 a.1.2)
    (c : Fin a.1.2 → ℤ) (L : Prices a.1.1 h) (N : ℕ) (x : Cell F) : Prop where
  view : InView (Feed.survey F) (head a x) (state x) N A (weight a c x) L
  labels : Labels (head a x) (state x)
  shelf : Feed.Shelf (state x).2 a.2.1.1 N x.2.2
  endAt : x.1 = false →
    Exhausted A (weight a c x) L (selected (head a x) (state x)) (remain a x)

theorem Model.valid (v : Model a A c L N x) (j : ℕ) : (entry a x L j).valid A c :=
  v.view.valid

theorem Model.opened (v : Model a A c L N x) (r : Decoder k δ d)
    (j : interrupted a x = false) (l : awake a x = true) :
    Open (head a x) A (weight a c x) L (state x) :=
  v.view.opened (Feed.lens r) (of_decide_eq_true l) j

theorem Model.started (q : InView (Feed.survey F) a s N A (markedCost c (marked a)) L)
    (labels : Labels a s) (shelf : Feed.Shelf s.2 a.2.1.1 N z) :
    Model a A c L N (beginAt a s z) := ⟨q,labels,shelf,by simp [beginAt]⟩

/-! Only positive-gain calls change the basis before repricing. -/
theorem Model.halt (v : Model a A c L N x)
    (done : Exhausted A (weight a c x) L (selected (head a x) (state x)) (remain a x)) :
    Model a A c L N (idle x) := ⟨v.view,v.labels,v.shelf,fun _ => done⟩

theorem Model.empty (v : Model a A c L N x) (b : awake a x = false) :
    Model a A c L N (idle x) := by
  apply v.halt
  intro J T e
  have h : ¬ 0 < (remain a x).card := of_decide_eq_false b
  exact eq_of_subset_of_card_le e.sub ((not_lt.mp h).trans (Nat.zero_le _))

theorem Model.waiting (v : Model a A c L N x) (r : Decoder k δ d)
    (j : interrupted a x = false) (l : awake a x = true)
    (b : removes d a x = false) : Model a A c L N (idle x) :=
  v.halt (zero_old (a:=head a x) (v.opened r j l) r (of_decide_eq_false b))

theorem Model.exchanged (v : Model a A c L N x) (r : Decoder k δ d) (size : 165 ≤ N)
    (j : interrupted a x = false) (l : awake a x = true) :
    Model a A c L N (pivot d a x) := by
  have g := v.opened r j l
  exact ⟨v.view.next (Feed.lens r) r g,v.labels.updated g r,
    Feed.shelf_update v.view r g le_rfl size,by simp [pivot]⟩

/-! A new observation updates its table and retains the represented basis. -/
theorem Model.raised (v : Model a A c L N x) (issuer : Phys.Uncut.Issuer F)
    (supply : Forest.Solves solver) (size : 165 ≤ N) (j : interrupted a x = true) :
    Model a A c L N (repriced solver a x) := by
  obtain ⟨_,b⟩ := (Feed.updated issuer supply).adjust v.view j
  refine ⟨b,?_,Feed.shelf_returned issuer supply v.view j le_rfl size,by simp [repriced]⟩
  exact v.labels.repriced v.view.toCurrent

theorem Model.next (v : Model a A c L N x) (r : Decoder k δ d)
    (issuer : Phys.Uncut.Issuer F) (supply : Forest.Solves solver) (size : 165 ≤ N) :
    Model a A c L N (step d solver a x) := by
  unfold step
  cases h : x.1
  · exact v
  simp only [ite_true]
  cases o : interrupted a x
  · cases l : awake a x
    · exact v.empty l
    cases b : removes d a x
    · exact v.waiting r o l b
    exact v.exchanged r size o l
  exact v.raised issuer supply size o

/-! Every running iteration diminishes a finite integer measure. -/
theorem raised_lt (v : Model a A c L N x) (b : x.1 = true)
    (j : interrupted a x = true) : loadAt a (repriced solver a x) < loadAt a x := by
  rw [loadAt,loadAt,ite_eq_left b]
  change Renew.load (head a (repriced solver a x)) (state (repriced solver a x))+1 < _
  exact Nat.add_lt_add_right (Nat.add_lt_add_left (fresh_drop j v.view.positive) _) 1

theorem moved_lt (b : x.1 = true) (r : removes d a x = true) :
    loadAt a (pivot d a x) < loadAt a x := by
  have m : (remain a (pivot d a x)).card < (remain a x).card := of_decide_eq_true r
  rw [loadAt,loadAt,ite_eq_left b]
  change Renew.load (head a (pivot d a x)) (state (pivot d a x))+1 < _
  apply Nat.add_lt_add_right
  unfold Renew.load
  refine lt_of_lt_of_le ?_ (Nat.le_add_right _ _)
  have z := distance_bound (selected (head a (pivot d a x)) (state (pivot d a x)))
    (marked (head a (pivot d a x)))
  have t := Nat.mul_le_mul_right (2*a.1.2+1) m
  rw [Nat.succ_mul] at t
  exact lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_succ_of_le z) _) t

theorem Model.shrinks (v : Model a A c L N x) (b : x.1 = true) :
    loadAt a (step d solver a x) < loadAt a x := by
  have h : loadAt a (idle x) < loadAt a x := by simp [loadAt,idle,b]
  rw [step,ite_eq_left b]
  split
  next j => exact raised_lt v b j
  split
  · split
    next p => exact moved_lt b p
    exact h
  exact h

/-! A fixed loop count suffices even for consecutive observations. -/
section

def fuel (a : Settings) := Renew.limit a + 1

def run (d : Reader F) (solver : Sparse.Input F → Sparse.Stage F)
    (a : Settings) (x : Cell F) : ℕ → Cell F
  | 0 => x
  | n+1 => step d solver a (run d solver a x n)

def finish (d : Reader F) (solver : Sparse.Input F → Sparse.Stage F)
    (a : Settings) (x : Cell F) := run d solver a x (fuel a)

variable (v : Model a A c L N x) (dec : Decoder k δ d)
    (svc : Phys.Uncut.Issuer F) (supply : Forest.Solves solver) (size : 165 ≤ N)
include v dec svc supply size

theorem Model.trace (n : ℕ) :
    Model a A c L N (run d solver a x n) ∧
    loadAt a (run d solver a x n) ≤ fuel a - n := by
  induction n with
  | zero =>
    refine ⟨v,?_⟩
    have b (w : Bool) : (if w then Renew.load (head a x) (state x)+1 else 0) ≤ fuel a := by
      cases w
      · exact Nat.zero_le _
      exact Nat.add_le_add_right (load_limit (head a x) (state x)) 1
    exact b x.1
  | succ n ih =>
    rw [run]
    refine ⟨ih.1.next dec svc supply size,?_⟩
    have h := ih.2
    cases b : (run d solver a x n).1
    · simp [step,b,loadAt]
    have l := ih.1.shrinks (d:=d) (solver:=solver) b
    omega

theorem Model.finished :
    Model a A c L N (finish d solver a x) ∧ (finish d solver a x).1 = false := by
  obtain ⟨m,b⟩ := v.trace dec svc supply size (fuel a)
  refine ⟨m,Bool.eq_false_iff.mpr (fun g => ?_)⟩
  change loadAt a (finish d solver a x) ≤ _ at b
  simp [loadAt,g] at b

end

/-! Each successful ID observation is a watch action at the old price. -/
def receipt (a : Settings) (x : Cell F) : NR53.Counts :=
  if x.1 then
    if interrupted a x then changes (head a x) (state x) else NR53.Counts.zero
  else NR53.Counts.zero

theorem notes (v : Model a A c L N x) (g : interrupted a x = true) :
    Prefix A c (entry a x L j) (entry a (repriced solver a x) L j)
      (changes (head a x) (state x)) := by
  change Prefix A c (entry a x L j) (Rescan.finish (head a x) (state x) L j)
    (changes (head a x) (state x))
  have b := (Prefix.start (v.valid j)).more (.watch (visible (head a x)))
  have e : observeNow (head a x) (state x) = true := g
  simpa only [entry,Rescan.snapshot,Rescan.finish,changes,Feed.adjusted e,
    NR53.Counts.append,NR53.Counts.zero,Nat.zero_add] using! b

theorem Model.record (v : Model a A c L N x) (r : Decoder k δ d) (j : ℕ) :
    Prefix A c (entry a x L j) (entry a (step d solver a x) L j) (receipt a x) := by
  unfold step receipt
  cases h : x.1
  · exact .start (v.valid j)
  simp only [ite_true]
  cases m : interrupted a x
  · cases l : awake a x
    · exact .start (v.valid j)
    cases b : removes d a x
    · exact .start (v.valid j)
    exact (Prefix.start (v.valid j)).more (.tie ((v.opened r m l).tie r))
  exact notes v m

/-! A trace without a movement still has a valid accounting prefix. -/
section
open Period.Stock

def counts (d : Reader F) (solver : Sparse.Input F → Sparse.Stage F)
    (a : Settings) (x : Cell F) (n : ℕ) :=
  Meter.accumulated (fun i => receipt a (run d solver a x i)) n

variable (v : Model a A c L N x) (dec : Decoder k δ d)
    (svc : Phys.Uncut.Issuer F) (supply : Forest.Solves solver) (size : 165 ≤ N)
include v dec svc supply size

theorem Model.history (j n : ℕ) :
    Prefix A c (entry a x L j) (entry a (run d solver a x n) L j)
      (counts d solver a x n) := by
  induction n with
  | zero => exact .start (v.valid j)
  | succ n ih =>
    rw [run,counts,Meter.accumulated]
    exact concat ih ((v.trace dec svc supply size n).1.record (solver:=solver) dec j)

theorem Model.nonincreasing (n : ℕ) :
    (remain a (run d solver a x (n+1))).card ≤ (remain a (run d solver a x n)).card :=
  card_le_card (((v.trace dec svc supply size n).1.record (solver:=solver) dec 0).account.sub)

theorem Model.sub (n : ℕ) : (remain a (run d solver a x n)).card ≤ (remain a x).card :=
  card_le_card ((v.history dec svc supply size 0 n).account.sub)

end

/-! A clean scan with no change was already exhausted. -/
theorem Model.unchanged (v : Model a A c L N x) (r : Decoder k δ d)
    (issuer : Phys.Uncut.Issuer F) (supply : Forest.Solves solver) (size : 165 ≤ N)
    (m : interrupted a x = false)
    (eq : (remain a (finish d solver a x)).card = (remain a x).card) :
    Exhausted A (weight a c x) L (selected (head a x) (state x)) (remain a x) := by
  cases h : x.1
  · exact v.endAt h
  cases l : awake a x
  · exact (v.empty l).endAt rfl
  cases b : removes d a x
  · exact (v.waiting r m l b).endAt rfl
  have less : (remain a (pivot d a x)).card < (remain a x).card := of_decide_eq_true b
  have f : ∀ n, (remain a (run d solver a x (n+1))).card < (remain a x).card := by
    intro n
    induction n with
    | zero => rwa [run,run,step,ite_eq_left h,ite_eq_right (Bool.eq_false_iff.mp m),
        ite_eq_left l,ite_eq_left b]
    | succ n ih => exact (v.nonincreasing r issuer supply size _).trans_lt ih
  exact ((f (Renew.limit a)).ne eq).elim

/-! Length-weighted credits for the high and low bands. -/
section
open Period.Stock

def released (a : Settings) (x y : Cell F) := (remain a x).card - (remain a y).card

def units (a : Settings) (x y : Cell F) : ℕ :=
  if x.1 then
    if a.2.1.1^8 < a.2.1.2 then a.2.1.1^16 else (released a x y+1)*a.2.1.1^15
  else 0

def saved (a : Settings) (A : Mat F a.1.1 a.1.2) (c : Fin a.1.2 → ℤ)
    (L : Prices a.1.1 h) (x : Cell F) : ℕ :=
  if x.1 then
    if a.2.1.1^8 < a.2.1.2 then
      if interrupted a x then 0 else
      (logarithm (head a x) A (weight a c x) L (state x)+1)*a.2.1.1^16
    else a.2.1.1^15
  else 0

def reserve (a : Settings) :=
  if a.2.1.1^8 < a.2.1.2 then factor a.1.1*a.2.1.1^16 else a.2.1.1^15

def extra (a : Settings) (m : ℕ) (b : NR53.Counts) :=
  if a.2.1.1^8 < a.2.1.2 then (factor a.1.1+1)*(m+coins b)*a.2.1.1^8
  else 2*m*a.2.1.1^15

theorem saved_bound : saved a A c L x ≤ reserve a := by
  unfold saved reserve
  split_ifs <;> try exact Nat.zero_le _
  · exact Nat.mul_le_mul_right _ Meter.capacity
  exact le_rfl

theorem extra_add (a : Settings) (m n : ℕ) (b f : NR53.Counts) :
    extra a (m+n) (b.append f) = extra a m b + extra a n f := by
  unfold extra coins NR53.Counts.append
  split_ifs <;> ring

end

/-! A high charge is paid either out of observations or out of the reserve. -/
theorem upper_covered (h : a.2.1.1^8 < a.2.1.2)
    (p : a.2.1.1^8 ≤ released a x y₀ + coins b) :
    units a x y₀ + saved a A c L y₀ ≤
      saved a A c L x + extra a (released a x y₀) b := by
  refine le_trans ?_ (Nat.le_add_left _ _)
  have j : units a x y₀ ≤ a.2.1.1^16 := by
    rw [units,ite_eq_left h]
    split <;> simp
  refine (Nat.add_le_add j saved_bound).trans ?_
  rw [extra,reserve,ite_eq_left h,ite_eq_left h]
  have s := Nat.mul_le_mul_right (a.2.1.1^8) (Nat.mul_le_mul_left (factor a.1.1+1) p)
  refine le_trans (le_of_eq ?_) s
  ring

theorem observed (h : a.2.1.1^8 < a.2.1.2)
    (b : x.1 = true) (j : interrupted a x = true) :
    units a x y₀ + saved a A c L y₀ ≤
      saved a A c L x + extra a (released a x y₀) (receipt a x) := by
  apply upper_covered h
  rw [receipt,ite_eq_left b,ite_eq_left j]
  exact (Rescan.clean (a:=head a x) (y:=state x) j).2.trans (Nat.le_add_left _ _)

theorem upper_idle (h : a.2.1.1^8 < a.2.1.2) (j : interrupted a x = false)
    (z : y₀.1 = false) :
    units a x y₀ + saved a A c L y₀ ≤ saved a A c L x := by
  rw [units,saved,saved]
  simp only [h,j,z,Bool.false_eq_true,ite_false,ite_true,add_zero]
  split
  · rw [Nat.succ_mul]
    exact Nat.le_add_left _ _
  exact le_rfl

/-! Only a strictly positive low-band exchange may request another call. -/
theorem low_never (t : a.2.1.2 < a.2.1.1^5) :
    interrupted a x = false := by
  have n := not_le.mpr t
  change (decide (a.2.1.1^5 ≤ a.2.1.2) && _) = false
  simp [n]

theorem low_not (t : a.2.1.2 < a.2.1.1^5) : ¬ a.2.1.1^8 < a.2.1.2 := by
  have u : 0 < a.2.1.1 := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h] at t
    simp at t
  exact not_lt.mpr (t.le.trans (Nat.pow_le_pow_right u (by decide)))

theorem low_credit (t : a.2.1.2 < a.2.1.1^5)
    (b : x.1 = true) (q : y₀.1 = true → 0 < released a x y₀) :
    units a x y₀ + saved a A c L y₀ ≤
      saved a A c L x + extra a (released a x y₀) (receipt a x) := by
  simp only [units,saved,extra,b,low_not t,ite_false,ite_true]
  rw [Nat.succ_mul,Nat.mul_assoc]
  split
  next g =>
    have p := Nat.mul_le_mul_right (a.2.1.1^15) (q g)
    rw [Nat.succ_mul,zero_mul,zero_add] at p
    omega
  omega

end NR53.Branched.Rescan.Outer.Guard
