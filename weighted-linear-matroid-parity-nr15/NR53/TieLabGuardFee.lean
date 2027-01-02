import NR53.TieLabGuardCertificate
import NR53.TieLabGuardCostLevel

/-! Changing the basis uses the currently exposed surface and restarts just one directory. -/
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

section
variable {x y₀ : Cell F}
  {B : ℕ} {A₀ : Mat F a.1.1 a.1.2}
  {q : Call F} {E : ℕ}

section
variable {i : ℕ}

structure Print (δ : ℝ) (z : Sheet F) (N : ℕ) (T : ℝ) : Prop where
  supported : Restart.Supported z
  charge : Restart.afterTime δ z ≤ 41020*T
  depth : Restart.readFactor z ≤ logFactor N

theorem printed (v : InView (Feed.survey F) a s N A w L)
    {l : Answer} {K : Selection a.1.2} {T : Selection a.1.1}
    (m : Masks l K T)
    (q : Tight A w L (selected a s) (live a s) K T)
    (p : 0 < δ) (le : a.2.1.1^15 ≤ i) (size : 165 ≤ N) :
    Print δ (sheet a.1.1 a.1.2 s.2.1.1 s.2.1.2.2 s.1 l s.2.1.2.1)
      N (basic δ a.2.1.1 N i) := by
  have d := Restart.invoice p v.full v.ordered m q v.sums
  have g := Feed.previous v le_rfl size
  have f := v.room.main
  have n : a.1.2+a.1.1 ≤ N := by omega
  exact ⟨Restart.supported v.full v.ordered m q v.sums,
    d.time.trans ((g.hand p n).trans (mul_le_mul_of_nonneg_left
      (enough_page v.positive le) (by norm_num))),d.read.trans g.books_log⟩

theorem printed_query (v : InView (Feed.survey F) a s N A w L)
    (q : Open a A w L s) (dec : Decoder k δ d)
    (p : 0 < δ) (le : a.2.1.1^15 ≤ i) (size : 165 ≤ N) :
    Print δ (book d a s) N (basic δ a.2.1.1 N i) :=
  printed v (Feed.same_mask a (update d a s)) (q.tie dec) p le size

end

/-! The call is charged according to the measured loss of singletons. -/
theorem read_price (v : InView (Feed.survey F) a s N A w L)
    (p : 0 < δ) (le : a.2.1.1^15 ≤ n) (f : fee k (call a s) ≤ n) :
    Reading.bill k δ (query a s) ≤ 499*basic δ a.2.1.1 N n := by
  have h := v.room.read k p
  rw [Rescan.page_eq v.positive] at h
  have x := basic_mono (δ:=δ) (N:=N) (u:=a.2.1.1) le
  have y := basic_mono (δ:=δ) (N:=N) (u:=a.2.1.1) f
  have z := basic_pos (δ:=δ) (N:=N) (u:=a.2.1.1) (i:=n)
  unfold basic at *
  linarith only [h,x,y,z]

theorem released_step (p : x.1 = true) (j : interrupted a x = false) (l : awake a x = true) :
    released a x (step d solver a x) = released a x (pivot d a x) := by
  rw [step,ite_eq_left p,ite_eq_right (Bool.eq_false_iff.mp j),ite_eq_left l]
  cases e : removes d a x
  · have q := of_decide_eq_false (show decide
        ((remain a (pivot d a x)).card < (remain a x).card) = false from e)
    change (remain a x).card - (remain a x).card = _
    rw [released,Nat.sub_eq_zero_of_le (not_lt.mp q),Nat.sub_self]
  rfl

theorem pay_query (v : Model a A c L N x) (p : x.1 = true) (t : Side a)
    (j : interrupted a x = false) (l : awake a x = true) (dec : Decoder k δ d) :
    fee k (call (head a x) (state x)) ≤ units a x (step d solver a x) := by
  let z := call (head a x) (state x)
  have e : z.2 = (a.2.1.1,a.2.1.2,false) := rfl
  change fee k z ≤ _
  simp only [fee,Interval.amount,e,units,p,Bool.false_eq_true,ite_false,ite_true]
  rcases t with t|t
  · rw [ite_eq_right (low_not t),ite_eq_right (low_not t),ite_eq_left t,Interval.low,
      released_step p j l]
    have n : (remain a (pivot d a x)).card + 2*z.1.profit (invoke k z) =
        (remain a x).card := (v.opened dec j l).volume dec
    have q : z.1.profit (invoke k z) ≤ released a x (pivot d a x) := by
      unfold released
      omega
    exact Nat.mul_le_mul_right _ (Nat.add_le_add_right q 1)
  simp only [t,ite_true,Interval.high,le_refl]

end

/-! The separate instruction invokes the uncapped ordinary solver. -/
def rapid (a : Settings) (s : State F) :=
  requestAt s.2.1.1 s.2.2 a.1.1 a.1.2 s.1 (a.2.1.1,a.2.1.2,true)

def urgent (d : Reader F) (a : Settings) (s : State F) :=
  reload a s (d (rapid a s))

def revised (d : Reader F) (a : Settings) (s : State F) : State F :=
  ((d (rapid a s)).2,Restart.resume (urgent d a s))

theorem rapid_fits (q : Current a A w L s) (p : 0 < (live a s).card) :
    (rapid a s).Fits A w L :=
  q.full.toGenuine.documented.read q.valid (card_pos.mp p) q.rows

theorem rapid_max (q : Current a A w L s) (p : 0 < (live a s).card)
    (v : Decoder k δ d) :
    MaxTie A w L (selected a s) (live a s) (selected a (revised d a s)) (live a (revised d a s)) := by
  have z := v.exact (rapid a s) (rapid_fits q p)
  rcases z.2.2.2.2 with r|⟨r,_⟩
  · exact r
  exact (r (ite_eq_left (show (dispatch (rapid a s).plan).2.2.2 = true from rfl))).elim

theorem rapid_print (r : InView (Feed.survey F) a s N A w L)
    (p : 0 < (live a s).card) (v : Decoder k δ d) (j : 0 < δ) (b : 165 ≤ N) :
    Print δ (urgent d a s) N (basic δ a.2.1.1 N (a.2.1.1^20)) :=
  printed r (Feed.same_mask a (revised d a s)) (rapid_max r.toCurrent p v).1 j
    (Nat.pow_le_pow_right r.positive (by decide)) b

/-! Price the full tie solver, including the old page reads. -/
theorem rapid_read (r : Room a s N) (k : ℕ) (e : 0 < δ) (z : 0 < a.2.1.1) :
    Reading.bill k δ (rapid a s) ≤ 499*basic δ a.2.1.1 N (a.2.1.1^20) := by
  let x := rapid a s
  have g := r.row
  have l := r.span
  have y : Rounds.supportExpense δ x ≤ Rounds.pageRate δ (a.2.1.1^12) N := by
    rw [Rescan.page_eq z]
    exact target_le e z (by change 2*height s+1 ≤ _;omega)
      (by change 12*(width s+1) ≤ _;omega) r.scale
  have b : charge k δ (dispatch x.plan) (13*x.size) ≤
      basic δ a.2.1.1 N (a.2.1.1^20) := by
    have p : fee k (dispatch x.plan) = a.2.1.1^20 := rfl
    refine mul_le_mul (Nat.cast_le.mpr ((min_le_left _ _).trans_eq p)) (Interval.rate_mono e
      (show a.2.1.1 ≤ a.2.1.1 from le_rfl) (by change 13*width s ≤ N;omega))
      (by unfold Interval.rate Route.multiplier;positivity) (by positivity)
  have p : Reading.bill k δ x = Rounds.baseExpense x +
      charge k δ (dispatch x.plan) (13*x.size) + Rounds.supportExpense δ x := by
    unfold Reading.bill Rounds.baseExpense Rounds.supportExpense
    ring
  have u : Rounds.baseExpense x ≤ 3*Rounds.pageRate δ (a.2.1.1^12) N := r.base e
  change Reading.bill k δ x ≤ _
  rw [p]
  have h : Rounds.pageRate δ (a.2.1.1^12) N ≤ basic δ a.2.1.1 N (a.2.1.1^20) := by
    rw [Rescan.page_eq z]
    exact basic_mono (Nat.pow_le_pow_right z (by decide))
  have t := basic_pos (δ:=δ) (u:=a.2.1.1) (N:=N) (i:=a.2.1.1^20)
  linarith only [y,b,u,h,t]

/-! All new fields and their size bounds after the uncapped pivot. -/
section
open Phys.Reader

theorem rapid_next (q : Current a A w L s) (p : 0 < (live a s).card)
    (v : Decoder k δ d) (r : Room a s N) (o : Labels a s) :
    let y := revised d a s
    Current a A w L y ∧ Room a y N ∧ Light y N ∧ Feed.DepthFit y N ∧ Labels a y := by
  intro y
  have g := (rapid_max q p v).1
  have z := Feed.same_mask a y
  obtain ⟨_,b,c,h,t⟩ := Restart.resumes q.full q.ordered z g
  have u : Rounds.Summed y.2.1.1 :=
    Rounds.summed_after (Restart.rejoin (Restart.along (urgent d a s)))
  have l : Current a A w L y := ⟨q.valid.exchange g,b,c,u,
    (Nat.mul_le_mul_left 5 h).trans q.rows,(card_le_card g.sub).trans q.entry⟩
  have n : runsReady y.2.1.1 := l.full.reader_ready l.sums
  have w := (tickets_le _).trans ((Collect.Rapid.Good.count n).trans_le
    ((Restart.resumed_branches (urgent d a s)).trans (q.full.tenfold q.ordered)))
  have m := (Restart.resumed_count (urgent d a s)).trans (q.full.tenfold q.ordered)
  have s₁ : height y ≤ height s := h
  have s₂ : width y ≤ width s := t
  obtain ⟨r₀,r₁,r₂,r₃,r₄⟩ := r
  refine ⟨l,?_,w.trans ?_,?_,Restart.Oriented.resumed q.full o z g⟩
  · constructor <;> omega
  · exact (by omega : 10*width s ≤ 152*N).trans
      (Nat.le_mul_of_pos_right _ (logFactor_pos N))
  apply Feed.depth_convert (x:=Restart.rejoin (Restart.along (urgent d a s))) rfl
  · omega
  exact m.trans (by change 10*width s ≤ N;omega)

end

end NR53.Branched.Rescan.Outer.Guard
