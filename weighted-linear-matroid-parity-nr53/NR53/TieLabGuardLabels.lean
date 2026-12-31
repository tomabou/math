import NR53.TieLabOuterSolver
import NR53.TieLabFeedAdmission

/-! Boundary labels survive an empty launch, a physical pivot and the R.3 update. -/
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

def Labels (a : Settings) (s : State F) :=
  Restart.Oriented (selected a s) s.2.1.2.2 s.2.1.2.1

theorem Labels.stationary (m : Labels a s) (q : Current a A w L s) :
    Labels a (Feed.refreshed a s) :=
  Restart.Oriented.resumed q.full m (Feed.same_mask a s) (.refl q.valid.basis)

theorem carried_orientation {K : Selection p} {f : Sheet F} {out : Raise.Done F}
    (tint : out.1.1.2.1 = (Restart.press f).1.1.2.1)
    (o : Restart.Oriented K (Restart.resume f).1.2.2 (Restart.resume f).1.2.1) :
    Restart.Oriented K (Feed.result f out).1.2.2 (Feed.result f out).1.2.1 := by
  intro i
  change tab false ((Restart.sent f).1.width out.1.1.2.1)
    (fun l => decide (l < ((Restart.sent f).1.ids out.1.1.2.1).1.2))
    (((Restart.sent f).1.output out.1.1.2.1).1 i.val) = true ↔ _
  rw [tint]
  exact o i

theorem Labels.repriced (m : Labels a s) (q : Current a A w L s) :
    Labels a (Feed.returned solver a s) :=
  carried_orientation (K:=selected a s) (f:=Feed.frame a s) (out:=(Feed.task a s).done solver)
    rfl (m.stationary q)

theorem Labels.updated (m : Labels a s) (q : Open a A w L s) (v : Decoder k δ d) :
    Labels a (update d a s) :=
  Restart.Oriented.resumed q.full m (Feed.same_mask a (update d a s)) (q.tie v)

/-! Tests for a stalled maximum and for a cutoff return. -/
theorem zero_old (q : Open a A w L s) (v : Decoder k δ d)
    (b : ¬(live a (update d a s)).card < (live a s).card) :
    Exhausted A w L (selected a s) (live a s) := by
  rcases (q.report v).2.2.2.2 with f | ⟨_,_,g⟩
  · exact fun _ _ e => eq_of_subset_of_card_le e.sub
      ((not_lt.mp b).trans (f.2 _ _ e))
  have g' : 0 < (call a s).1.profit (answer d a s).1.1 := g
  rw [q.returned v] at g'
  have := q.volume v
  omega

theorem stopped_at (q : Open a A w L s) (v : Decoder k δ d)
    (b : a.2.1.1^5 ≤ a.2.1.2) :
    Exhausted A w L (selected a (update d a s)) (live a (update d a s)) ∨
      k*radius a ≤ (call a s).1.length (invoke k (call a s)) := by
  rcases (q.report v).2.2.2.2 with f | ⟨n,e,_⟩
  · exact Or.inl f.exhausted
  have u : 0 < a.2.1.1 := by
    by_contra! z
    have t := q.nearby
    rw [radius,Nat.eq_zero_of_le_zero z] at t
    simp at t
  have r := Nat.pow_le_pow_right u (show 5 ≤ 8 by decide)
  have a₀ : (call a s).2 = (a.2.1.1,a.2.1.2,false) := rfl
  have y : stopAt k (call a s) = k*radius a := by
    change stopAt k (call a s) ≠ (call a s).1.r at n
    simp only [stopAt,a₀,Bool.false_eq_true,ite_false,cut,radius] at n ⊢
    split_ifs at n ⊢ <;> omega
  exact Or.inr (by rw [← y,← q.returned v]; exact e)

/-! Common prices permit only logarithmically many consecutive unmarked short exchanges. -/
section
open NR53.Branched.Rescan.Period.Stock
open NR53.Branched.Rounds (bits bits_lt)

def logarithm (a : Settings) (A : Mat F a.1.1 a.1.2)
    (w : Fin a.1.2 → ℤ) (L : Prices a.1.1 h) (s : State F) :=
  Meter.height A w L (marked a) (visible a) (selected a s) (live a s) a.2.1.1

theorem retry (q : InView (Feed.survey F) a s N A w L)
    (g : Open a A w L s) (v : Decoder k δ d) (p : 32 ≤ k)
    (b : a.2.1.1^5 ≤ a.2.1.2) (drop : (live a (update d a s)).card < (live a s).card)
    (small : (live a s).card-(live a (update d a s)).card < radius a)
    (clean : errorCount a (update d a s) < radius a) :
    logarithm a A w L (update d a s) + 1 ≤ logarithm a A w L s := by
  have l := q.leg (Feed.lens v) v g b
  have a' := Meter.ceiling (g.tie v) (u:=a.2.1.1) (Z₀:=marked a) (E:=visible a) clean
  apply bits_lt ((Nat.sub_pos_of_lt drop).trans_le a')
  rw [Nat.mul_comm,← Nat.le_div_iff_mul_le (by decide : 0 < 2)]
  apply Finset.sup_le
  intro x _
  split
  next r =>
    rcases stopped_at g v b with y|y
    · rw [y _ _ r.1,Nat.sub_self]
      exact Nat.zero_le _
    obtain ⟨_,m⟩ := l.progress p y r.1 r.2
    have u' := Meter.ceiling (l.out.trans r.1) r.2
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 2)]
    unfold radius at small
    omega
  exact Nat.zero_le _

end

/-! The visible retry loop reads marks, IDs and a sparse directory. -/
abbrev Cell (F : Type) := Bool × Renew.Packet F × Slim.Start F
abbrev Port (F : Type) := Bool × Feed.Plain F × Slim.Start F

def beginAt (a : Settings) (s : State F) (z : Slim.Start F) : Cell F :=
  (true,(a.2.2,s),z)
def head (a : Settings) (x : Cell F) := focus a x.2.1
def state (x : Cell F) := x.2.1.2
def port (a : Settings) (x : Cell F) : Port F :=
  (x.1,(head a x,Feed.thin (state x)),x.2.2)
def entry (a : Settings) (x : Cell F) (L : Prices a.1.1 h) (j : ℕ) :=
  Rescan.snapshot (head a x) (state x) L j
def remain (a : Settings) (x : Cell F) := live (head a x) (state x)
def interrupted (a : Settings) (x : Cell F) := observeNow (head a x) (state x)
def awake (a : Settings) (x : Cell F) := decide (0 < (remain a x).card)
def weight (a : Settings) (c : Fin a.1.2 → ℤ) (x : Cell F) :=
  markedCost c (marked (head a x))
def idle (x : Cell F) : Cell F := (false,x.2)
def loadAt (a : Settings) (x : Cell F) :=
  if x.1 then Renew.load (head a x) (state x)+1 else 0
def repriced (g : Sparse.Input F → Sparse.Stage F) (a : Settings) (x : Cell F) : Cell F :=
  let y := (head a x,state x)
  (true,((fresh y.1 y.2,(Feed.routine g y).1),(Feed.routine g y).2),Feed.stand g y)
def pivot (d : Reader F) (a : Settings) (x : Cell F) : Cell F :=
  let b := head a x
  (true,(b.2.2,update d b (state x)),Restart.slotInput (book d b (state x)))
def removes (d : Reader F) (a : Settings) (x : Cell F) :=
  decide ((remain a (pivot d a x)).card < (remain a x).card)
def step (d : Reader F) (g : Sparse.Input F → Sparse.Stage F) (a : Settings) (x : Cell F) :=
  if x.1 then
    if interrupted a x then repriced g a x else
    if awake a x then
      if removes d a x then pivot d a x else idle x
    else idle x
  else x

end NR53.Branched.Rescan.Outer.Guard
