import NR53.InitLabPeriodDriverNote
import NR53.TieLabChosenStop
import NR53.InitLabPeriodMotorInner

/-! Preserve the execution up to the last call and its exact total. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
namespace Bound

section
open Phase Forest
namespace Turn
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ} {Q : I → ℕ}
  {δ : ℝ} {k K : ℕ} {e : Stock.Engine F k δ}
  {M j H N rank n t : ℕ} {ι : Type*}
namespace Driver
variable {D : Driver F ι} {Link : ι → ι → Prop} {a : ℕ → ι} {i j' : ι}

theorem Journey.patched (z : D.Journey e K M N rank H Link a n) :
    ChosenTrace e (D.x ∘ a) (D.fees e a n) (D.cuts e a n)
      (D.width ∘ a) (D.permit e ∘ a) K M N (D.j ∘ a) rank H n := by
  constructor
  · intro t h
    rw [fees_at h,cuts_at h]
    exact z.trace.ready t h
  · intro t h
    rw [fees_at h.le]
    exact z.trace.next t h
  · intro t h
    rw [fees_at h]
    exact z.trace.stop t h
  intro t h
  rw [fees_at h.le]
  exact z.trace.progress t h

def bill (D : Driver F ι) (a : ℕ → ι) (k : ℕ) (δ : ℝ) (M n : ℕ) :=
  visitTotal (D.x ∘ a) (D.fee ∘ a) (D.width ∘ a) k δ M (D.j ∘ a) n

theorem same_bill :
    visitTotal (D.x ∘ a) (D.fees e a n) (D.width ∘ a) k δ M (D.j ∘ a) n =
      D.bill a k δ M n := by
  apply Finset.sum_congr rfl
  intro t h
  rw [fees_at (Nat.le_of_lt_succ (Finset.mem_range.mp h))]
  rfl

theorem same_end :
    (D.x (a n)).selectedStop e (D.fees e a n n) (D.width (a n)) (D.permit e (a n))
      (D.fees e a n (n+1)) (D.cuts e a n (n+1)) (D.note e a n (n+1)) = D.ending e (a n) := by
  rw [fees_at le_rfl,fees,cuts,note_end]
  rfl

/-! The loop reads only the initial physical request and outputs the last exchange and numerical state. -/
theorem program (h : 0 < δ) (u : δ ≤ 1/2)
    {B : I → Type*} {Y : ∀ i, Driver F (B i)}
    {R : ∀ i, B i → B i → Prop} {seq : ∀ i, ℕ → B i}
    {M₀ N₀ r₀ H₀ n₀ : I → ℕ}
    (g : ∀ i, (Y i).Journey e K (M₀ i) (N₀ i) (r₀ i) (H₀ i) (R i) (seq i) (n₀ i)) :
    Paced F (fun i => (Y i).entrance (seq i 0))
      (fun i => (Y i).ending e (seq i (n₀ i)))
      (fun i => (Y i).bill (seq i) k δ (M₀ i) (n₀ i)) (fun i => logFactor (M₀ i)) := by
  have y := driven (x:=fun i => (Y i).x ∘ seq i)
    (f:=fun i => (Y i).fees e (seq i) (n₀ i))
    (c:=fun i => (Y i).cuts e (seq i) (n₀ i))
    (w:=fun i => (Y i).width ∘ seq i)
    (p:=fun i => (Y i).permit e ∘ seq i)
    (s:=fun i => (Y i).note e (seq i) (n₀ i))
    (j:=fun i => (Y i).j ∘ seq i)
    (M:=M₀) (N:=N₀) (rank:=r₀) (H:=H₀) (n:=n₀)
    h u (fun i => (g i).patched) (fun i => (g i).steered)
  have a := Paced.input (F:=F) (a:=fun i => (Y i).entrance (seq i 0))
    (Q:=fun i => logFactor (M₀ i))
    (T:=fun i => (Y i).bill (seq i) k δ (M₀ i) (n₀ i))
  have b := y.mono (U:=fun i => (Y i).bill (seq i) k δ (M₀ i) (n₀ i))
    (fun _ => same_bill.le)
  refine ((a.congr ?_).seq b).congr (fun _ => same_end)
  intro i
  rw [note_at (Nat.zero_le _)]
  rfl

/-! Keep the cost index and the numerical history on the links between the same calls. -/
section
open Snapshot Stock Stock.Meter NR53.Interval
variable {u d p h : ℕ} {A : Mat F d p} {base c : Fin p → ℤ} {Z E J : Selection p}
  {before : ι → Snapshot d p h} {prices : ι → Prices d h} {counts : ι → NR53.Counts}
  {Y : Snapshot d p h} {last : NR53.Counts} {P₀ R₀ : ℝ}

structure Balance (D : Driver F ι) (e : Stock.Engine F k δ)
    (Link : ι → ι → Prop) (u t : ℕ) (A : Mat F d p) (base c : Fin p → ℤ)
    (Z E : Selection p) (before : ι → Snapshot d p h) (prices : ι → Prices d h)
    (counts : ι → NR53.Counts) : Prop where
  charge : ∀ i, D.j i = surcharge ((D.reachedTurn i).charges e)
  edge : ∀ i l, Link i l → Edge k u t A c Z E
    (prices i) (before i).chosen (before i).live (prices l) (before l).chosen (before l).live
      (D.reachedTurn i).request ((D.reachedTurn i).charges e)
  history : ∀ i l, Link i l → Prefix A base (before i) (before l) (counts i)
  clock : ∀ i l, Link i l → u^5*(D.x i).steps (D.width i) ≤ (counts i).area
  advance : ∀ i l o, Link i l → Link l o → ((D.reachedTurn i).charges e).2.2 = false →
    Progress u (before l) (before o) (counts l) 1

def evolution (before : ι → Snapshot d p h) (Y : Snapshot d p h)
    (a : ℕ → ι) (n i : ℕ) :=
  if i ≤ n then before (a i) else Y

def expense (counts : ι → NR53.Counts) (last : NR53.Counts)
    (a : ℕ → ι) (n i : ℕ) :=
  if i < n then counts (a i) else last

def total (counts : ι → NR53.Counts) (last : NR53.Counts) (a : ℕ → ι) (n : ℕ) :=
  accumulated (expense counts last a n) (n+1)

/-! Splice the final settlement into the accumulated motion and progress account. -/
section
variable (r : D.Journey e K M N rank H Link a n)
  (b : D.Balance e Link u t A base c Z E before prices counts)

section

include r b

theorem Journey.history (g : Prefix A base (before (a n)) Y last) :
    ∀ i ≤ n, Prefix A base (evolution before Y a n i)
      (evolution before Y a n (i+1)) (expense counts last a n i) := by
  intro i h
  rcases h.eq_or_lt with rfl|w
  · simpa only [evolution,expense,le_refl,ite_true,Nat.not_succ_le_self,
      lt_self_iff_false,ite_false] using g
  simp only [evolution,expense,w.le,Nat.succ_le_of_lt w,w,ite_true]
  exact b.history _ _ (r.link _ w)

theorem Journey.clocked (g : (D.x (a 0)).kit.tick = 0)
    (endClock : u^5*(D.x (a n)).steps (D.width (a n)) ≤ last.area) :
    Chosen.Clocked (D.x ∘ a) (D.width ∘ a) u n (expense counts last a n) := by
  refine ⟨g,?_⟩
  intro i h
  rcases h.eq_or_lt with rfl|w
  · rw [expense,ite_eq_right (lt_irrefl _)]
    exact endClock
  rw [expense,ite_eq_left w]
  exact b.clock _ _ (r.link _ w)

theorem Journey.progression (i : ℕ) (g : i+1 < n)
    (l : ((D.reachedTurn (a i)).charges e).2.2 = false) :
    Progress u (evolution before Y a n (i+1))
      (evolution before Y a n (i+2)) (expense counts last a n (i+1)) 1 := by
  rw [evolution,evolution,expense,ite_eq_left g.le,ite_eq_left (Nat.succ_le_of_lt g),
    ite_eq_left g]
  exact b.advance _ _ _ (r.link _ (Nat.lt_of_succ_lt g)) (r.link _ g) l

end

/-! Link the observed price requests to the search report and to the selected phase exit. -/
section

include r b

omit r in
theorem Balance.surcharge_eq :
    D.j ∘ a = Chosen.surchargeAt e (D.x ∘ a) (D.fee ∘ a) (D.width ∘ a) :=
  funext fun i => b.charge (a i)

theorem Journey.receipts (out : SearchStep k u t A c (prices (a n)) Z E
    (before (a n)).chosen (before (a n)).live J Y.live
    (D.reachedTurn (a n)).request ((D.reachedTurn (a n)).charges e)) :
    Chosen.Reports e (D.x ∘ a) (D.fee ∘ a) (D.width ∘ a) u t A c Z E
      (fun i => (before (a i)).chosen) (fun i => (before (a i)).live)
      (prices ∘ a) n J Y.live :=
  ⟨fun i h => b.edge _ _ (r.link i h),out⟩

omit b in
theorem Journey.ended (scale : (D.x (a n)).scale = u)
    (last : (D.reachedTurn (a n)).kit.tick < u^2 →
      ((D.reachedTurn (a n)).charges e).2.1 = false →
      D.permit e (a n) = false ∨ ((D.reachedTurn (a n)).reversal e).live = 0 → 0 < j) :
    Chosen.Ended e (D.x ∘ a) (D.fee ∘ a) (D.width ∘ a) u n j :=
  Chosen.ended_if r.trace scale last

end

/-! The exact run and the numerical prefix share all internal charges and the final settlement. -/
section

include r b

theorem Journey.tally (pk : 32 ≤ k) (uk : 0 < u) (sm : u^5 ≤ t) (lg : t ≤ u^8)
    (zero : (D.x (a 0)).kit.tick = 0) (scale : (D.x (a n)).scale = u)
    (out : SearchStep k u t A c (prices (a n)) Z E
      (before (a n)).chosen (before (a n)).live J Y.live
      (D.reachedTurn (a n)).request ((D.reachedTurn (a n)).charges e))
    (history : Prefix A base (before (a n)) Y last)
    (tick : u^5*(D.x (a n)).steps (D.width (a n)) ≤ last.area)
    (obs : D.j (a n)*u^8 ≤ coins last)
    (exit : (D.reachedTurn (a n)).kit.tick < u^2 →
      ((D.reachedTurn (a n)).charges e).2.1 = false →
      D.permit e (a n) = false ∨ ((D.reachedTurn (a n)).reversal e).live = 0 → 0 < j) :
    Tally A base δ u M P₀ R₀ (before (a 0)) Y (total counts last a n) j
      (D.bill a k δ M n + P₀ + D.j (a n)*R₀) := by
  have q := r.trace
  rw [b.surcharge_eq] at q
  have start : evolution before Y a n 0 = before (a 0) := ite_eq_left (Nat.zero_le n)
  have finish : evolution before Y a n (n+1) = Y := ite_eq_right (by omega)
  have drop : (before (a 0)).live.card - Y.live.card ≤
      (evolution before Y a n 0).live.card - (evolution before Y a n (n+1)).live.card := by
    rw [start,finish]
  have paid : Chosen.surchargeAt e (D.x ∘ a) (D.fee ∘ a) (D.width ∘ a) n * u^8 ≤
      coins (expense counts last a n n) := by
    rw [← b.surcharge_eq,expense,ite_eq_right (lt_irrefl _)]
    exact obs
  have z := Chosen.excursion (P₀:=P₀) (R₀:=R₀) (states:=evolution before Y a n)
    q (r.receipts (Y:=Y) b out) pk uk sm lg (r.history b history)
    (r.clocked b zero tick) (r.progression b) drop (r.ended scale exit) paid
  rw [start,finish,← b.surcharge_eq] at z
  exact z

end

end

/-! The numerical history between two calls refers to the very same turn and reply as the executable driver. -/
section
variable {l o : ι}

section

def priceAt (D : Driver F ι) (d h : ℕ) (i : ι) :=
  Motor.path (D.state i) d h ((D.x i).steps (D.width i))

structure Transfer (D : Driver F ι) (e : Stock.Engine F k δ)
    (u t : ℕ) (A : Mat F d p) (base c : Fin p → ℤ)
    (Z E : Selection p) (before : ι → Snapshot d p h)
    (counts : ι → NR53.Counts) (i l : ι) : Prop where
  go : D.go e i = true
  turn : D.x l = (D.x i).afterCall e (D.fee i) (D.width i)
  state : D.saved e i = D.state l
  position : Motor.Position A base u (D.state l) (before l) (D.width l)
  landing : ∃ R T, Motor.Landing A base u (D.state i) (before i) (D.width i)
    (D.reply e i) ((D.reachedTurn i).charges e) R T E (before l) (counts i) ∧
      SearchStep k u t A c (D.priceAt d h i) Z E (before i).chosen (before i).live R T
        (D.reachedTurn i).request ((D.reachedTurn i).charges e)

variable (z : D.Transfer e u t A base c Z E before counts i l)
include z

theorem Transfer.arrived : (D.reply e i).2.1 = true :=
  (proceed_iff.mp z.go).2.1

theorem Transfer.prepared :
    Motor.Position A base u ((D.state i).next (D.reply e i)) (before l) (D.width l) := by
  change Motor.Position _ _ _ (D.saved e i) _ _
  rw [z.state]
  exact z.position

theorem Transfer.next : D.Next e i l := by
  refine ⟨z.turn,z.state,?_⟩
  intro _ y
  obtain ⟨_,_,q,_⟩ := z.landing
  exact q.next_width z.arrived y z.prepared

end

/-! The same transfer supplies the progress certificate and the matching numerical edge. -/
section
variable (z : D.Transfer e u t A base c Z E before counts i l)

include z

theorem Transfer.edge :
    Edge k u t A c Z E (D.priceAt d h i) (before i).chosen (before i).live
      (D.priceAt d h l) (before l).chosen (before l).live
        (D.reachedTurn i).request ((D.reachedTurn i).charges e) := by
  obtain ⟨_,_,q,r⟩ := z.landing
  refine ⟨(proceed_iff.mp z.go).2.2.1,?_,?_⟩
  · rw [q.chosen,q.live]
    exact r
  intro p
  rw [priceAt,← z.state]
  exact q.frozen p z.prepared (min_le_left _ _)

theorem Transfer.advance (v : D.Transfer e u t A base c Z E before counts l o)
    (p₀ : ((D.reachedTurn i).charges e).2.2 = false) :
    Progress u (before l) (before o) (counts l) 1 := by
  obtain ⟨_,_,q,_⟩ := z.landing
  obtain ⟨_,_,r,_⟩ := v.landing
  obtain ⟨f,a⟩ := q.fresh z.arrived p₀
  change (D.saved e i).moving = true at f
  change (D.saved e i).elapsed = 0 at a
  rw [z.state] at f a
  exact r.progress f a v.arrived

omit z in
theorem balance_of_transfers
    (j : ∀ i, D.j i = surcharge ((D.reachedTurn i).charges e))
    (tr : ∀ i l, Link i l → D.Transfer e u t A base c Z E before counts i l) :
    D.Balance e Link u t A base c Z E before (D.priceAt d h) counts := by
  refine ⟨j,fun _ _ p => (tr _ _ p).edge,?_,?_,fun _ _ _ p q => (tr _ _ p).advance (tr _ _ q)⟩
  · intro i l p
    obtain ⟨_,_,r,_⟩ := (tr _ _ p).landing
    exact r.history
  intro i l p
  obtain ⟨_,_,r,_⟩ := (tr _ _ p).landing
  exact r.area

end

end

end

end Driver
end Turn
end

/-! Refresh the degree table only at a completed endpoint. A truncated width preserves its original plan. -/
namespace Motor
open Finset Phase Forest Locations
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {T₀ : I → ℝ} {Q : I → ℕ}
  {d p h i j u : ℕ} {S : Selection d} {J K : Selection p} {A : Mat F d p}
  {s : State} {b : Reply} {X Y : Snapshot d p h} {c : Fin p → ℤ}
open Snapshot Stock.Meter
variable {G : Locations d h (sitesAt s h)} {f : Fin (sitesAt s h) → ℕ}
  {k : Fin (sitesAt s h)}
variable {w : ℕ} {Z : Selection p} {T : Selection d} {E R : Selection p}
  {sig : Stock.Ticket} {b₀ : NR53.Counts}
open Stock NR53.Interval
variable {W : Snapshot d p h} {q B : NR53.Counts} {τ : ℕ}

section

def departure (s : State) (hit : Bool) (a : Mem ℤ) :=
  if hit then s.replaceFees a else s

def leave (hit permit : Bool) := hit && !permit

def lastCharge (hit permit : Bool) : ℕ := if leave hit permit then 1 else 0

theorem Size.departure (v : Size s u j) (hit : Bool) (a : Mem ℤ) :
    Size (Motor.departure s hit a) u j := by
  unfold Motor.departure
  split
  · exact v.replaceFees a
  exact v

theorem fixed_departure :
    Fixed F (fun x : (State × Bool × Bool) × Mem ℤ =>
      (departure x.1.1 x.1.2.1 x.2,leave x.1.2.1 x.1.2.2)) := by
  have t := Fixed.var (F:=F) (X:=(State × Bool × Bool) × Mem ℤ)
  have v := (t.fst.fst.fst.fst.pair (t.snd.pair t.fst.fst.fst.snd.snd)).pair t.fst.fst.snd
  exact (t.fst.snd.fst.branch v t.fst.fst).pair (t.fst.snd.fst.both t.fst.snd.snd.neg)

variable (z : Landing A c u s Y w b sig R T E W q)
include z

theorem Landing.stays (full : Completed A K ∅) (r : 0 < u)
    (v : leave b.2.1 (s.permit b u) = false) (a : Mem ℤ)
    (fee : ∀ i : Fin p, a i.val = markedCost c W.marks i) :
    ∃ j, Position A c u (departure (s.next b) b.2.1 a) W j := by
  cases t : b.2.1 with
  | false =>
    rw [departure,ite_eq_right (by decide)]
    exact ⟨_,z.resume t⟩
  | true =>
    rw [departure,ite_eq_left rfl]
    have g : s.permit b u = true := by simpa [leave,t] using v
    obtain ⟨j,l,_⟩ := z.reissue t full r g a fee
    exact ⟨j,l⟩

theorem Landing.stops (full : Completed A K ∅) (r : 0 < u)
    (v : leave b.2.1 (s.permit b u) = true) (a : Mem ℤ) :
    sig.2.2 = false ∧ W.Ready A c ∧ Header (departure (s.next b) b.2.1 a) W ∧
      (W.live.card < u^5 ∨ separate (departure (s.next b) b.2.1 a).1 = true) := by
  simp only [leave,Bool.and_eq_true,Bool.not_eq_true'] at v
  rw [departure,ite_eq_left v.1]
  exact z.leaves v.1 full r v.2 a

end

/-! The last charge occurs only at a genuine return to the outer rules. Reaching the clock alone incurs no such charge. -/
section
variable {δ : ℝ} {κ t : ℕ} {a : Turn F} {e : Engine F κ δ}
  {z : NR53.Interval.Request F} {m : Mem ℕ} {V : Selection p}
open Substitute.Pool (chosen chosen_iff)

theorem Landing.permitted_nonempty (r : Landing A c u s Y w b sig R T E W q)
    (v : b.2.1 = true) (g : s.permit b u = true) (m : 0 < u) :
    0 < T.card := by
  rcases (r.trial.post.mpr v).permit.mp g with p|p
  · exact (r.trial.retry_live (r.trial.flags.retry.symm.trans p)).2
  exact (pow_pos m _).trans_le p.1

theorem Landing.exit_paid
    (r : Landing A c u s Y w (a.feedback e s.feesAt w)
      ((a.runChosen s.feesAt w).charges e) R T E W q)
    (s₀ : a.scale = u) (m : 0 < u)
    (n : ((a.runChosen s.feesAt w).reversal e).live = T.card)
    (small : (a.runChosen s.feesAt w).kit.tick < u^2)
    (x : s.permit (a.feedback e s.feesAt w) a.scale = false ∨
      ((a.runChosen s.feesAt w).reversal e).live = 0) :
    0 < lastCharge (a.arrived w) (s.permit (a.feedback e s.feesAt w) a.scale) := by
  have y : (a.runChosen s.feesAt w).within = true := by
    rw [Turn.within,decide_eq_true_eq,Turn.runChosen,Turn.scale_chosen,s₀]
    exact small
  have hit : a.arrived w = true := Bool.eq_true_of_not_eq_false
    (fun g => Bool.noConfusion (y.symm.trans (Turn.chosen_expired g)))
  rw [s₀,n] at x
  rw [s₀]
  have k : s.permit (a.feedback e s.feesAt w) u = false := by
    rcases x with v|v
    · exact v
    exact Bool.eq_false_iff.mpr (fun p => (r.permitted_nonempty hit p m).ne' v)
  rw [lastCharge,leave,hit,k]
  exact Nat.one_pos

end

end Motor

end Bound

end NR53.Branched.Rescan.Period
