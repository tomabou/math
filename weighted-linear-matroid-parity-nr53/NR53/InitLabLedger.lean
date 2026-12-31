import NR53.InitLabCardCost
import NR53.WideLabReceipt
import NR53.InitLabAdvanceCost
import NR53.CurlewResume
import NR53.DuskFuel
import NR53.InitLabDeposits

/-! Before the duration is known, only the touch list of the next entry is pending. All older events have been written in order. Each write uses one bounded address. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look.ScanEnv.Initial
open Finset Skew Skew.Hubs Wedge Classical Phys Phys.Uncut
variable {F X : Type} [Field F] [DecidableEq F] {n m k i j t : ℕ}
  {U H : Type} [Fintype U]
  {D : Family F (Fin n) U} {R : Hubs D H} {x old : Cabinet F}
  {P : H → FamilyOut F (Fin n)} {w : Look R x P}
  {v : Look w.peel.hubs (hopBack x) w.peel.parts}
  {u u' pins : Mem ℕ} {a b : Fin n}
open Reserve Reserve.Strand OrderTree
open Phys.Uncut.Timeline.Track
variable {z : Calendar} {A A' : PriceIndex} {d roots : Ids}
  {I : Type*} {T : I → ℝ}
open Reserve.Bundle

section
open Archive.Wide
variable {d₀ : Reserve.Shelf} {s₀ : Finset (Fin n)} {u₁ : Shears F}
  {c : Mem F} {prev : Mem Bool} {e : Event F}

abbrev ArchiveState (F : Type) := Mem (Event F) × Archive.File (Touch F)
abbrev ArchiveHeader (F : Type) := ℕ × (ℕ × Data F) × ArchiveState F
abbrev ArchiveResult (F : Type) := Mem (Event F) × Mem (ℕ × ℕ)

def emptyTape (F : Type) [Field F] : Mem (Event F) :=
  fun _ => ((0,((0,0),(fun _ => 0),(fun _ _ => 0),fun _ => 0)),0,fun _ => noCard F)

def envelope (i : ℕ) (x : Cabinet F) (q : ArchiveState F) : ArchiveHeader F :=
  (i,(elapsed x,Archive.now x),q)

def posted (u : ArchiveHeader F) :=
  store u.2.2.1 u.1 (u.2.1,u.2.2.2)

def tapeSize (i : ℕ) (q : ArchiveState F) := recordCost q.1 i + (q.2.1 + 1)

theorem posted_size (u : ArchiveHeader F) :
    recordCost (posted u) (u.1+1) = tapeSize u.1 u.2.2 := by
  unfold tapeSize recordCost
  rw [sum_range_succ]
  congr 1
  · exact sum_congr rfl fun i h => by simp [posted,store,(mem_range.mp h).ne]
  simp [posted,costOf]

theorem fixed_emptyTape (F X : Type) [Field F] [DecidableEq F] :
    Fixed F (fun _ : X => emptyTape F) := by
  have z := Fixed.num (F:=F) (X:=X) 0
  have a := Fixed.lit (F:=F) (X:=X) 0
  have d := (z.pair z).pair (z.empty.pair (a.empty.empty.pair a.empty))
  exact ((z.pair d).pair (z.pair (fixed_noCard F X).empty)).empty

theorem fixed_posted {u : X → ArchiveHeader F} (a : Fixed F u) :
    Fixed F (fun x => posted (u x)) :=
  a.snd.snd.fst.put a.fst (a.snd.fst.pair a.snd.snd.snd)

structure Recording (old : Cabinet F) (n i : ℕ) (x : Cabinet F) (q : ArchiveState F) : Prop where
  state : x = hopBack^[i] old
  logged : ∀ j < i, Archive.Wide.Shows (hopBack^[j] old) n (Archive.Wide.incoming old j) (q.1 j)
  pending : Archive.Wide.Shows x n (Archive.Wide.incoming old i) ((elapsed x,Archive.now x),q.2)

namespace Recording
variable {q : ArchiveState F} (h : Recording old n i x q)
include h

theorem posted_ok : ∀ j < i+1,
    Archive.Wide.Shows (hopBack^[j] old) n (Archive.Wide.incoming old j) (posted (envelope i x q) j) := by
  intro j b
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ b) with a|rfl
  · simpa [posted,envelope,store,a.ne] using h.logged j a
  rw [← h.state]
  simpa [posted,envelope,store] using h.pending

theorem push {u : Archive.File (Touch F)}
    (j : Archive.Wide.Shows (hopBack x) n (Archive.flags x)
      ((elapsed (hopBack x),Archive.now (hopBack x)),u)) :
    Recording old n (i+1) (hopBack x) (posted (envelope i x q),u) := by
  refine ⟨by rw [Function.iterate_succ_apply',← h.state],h.posted_ok,?_⟩
  rw [Archive.Wide.incoming,← h.state]
  exact j

theorem complete {u : Mem (ℕ × ℕ)}
    (j : ∀ k < n, Archive.flags x k = false →
      u k = (((hopBack x).2 k).1,((hopBack x).2 k).2.1)) :
    Archive.Wide.Realized (posted (envelope i x q)) old n (i+1) u := by
  refine ⟨h.posted_ok,?_⟩
  rw [Archive.Wide.incoming,Function.iterate_succ_apply',← h.state]
  exact j

end Recording

end

/-! On an unchanged step the expiration board and root counts stay fixed. Only the shared clock must advance. -/
def tickDates (z : Calendar) (t : ℕ) : Calendar := ((z.1.1+t,z.1.2),z.2)

theorem fixed_tickDates {a : X → Calendar} {b : X → ℕ} (q : Fixed F a) (r : Fixed F b) :
    Fixed F (fun x => tickDates (a x) (b x)) :=
  ((q.fst.fst.inc r).pair q.fst.snd).pair q.snd

theorem shut (w : Look R x P) (h : Unchanged x n) (i : Fin n) : i ∉ w.openingRoots := by
  obtain ⟨q,k,r,d,m⟩ := h
  have t := d m
  rw [r] at t
  have c : EchoCheck.closed (climb x) = true := t.1
  intro z
  exact (EchoCheck.closed_iff _).mp c _ (i.isLt.trans_eq w.state.root.data.length.symm)
    ((w.flags i).mpr (mem_filter.mp z).2.1)

theorem InDate.skip (r : InDate w old z)
    (v : Look w.peel.hubs (hopBack x) w.peel.parts) (h : Unchanged x n) :
    InDate v old (tickDates z (elapsed x)) := by
  have s := h.still v
  refine ⟨r.cold.next v ?_,?_,r.valid⟩
  · intro i _ p
    rw [s.pin] at p
    exact same_count w z.1.2 i (shut w h i) p
  intro i
  refine (r.roots i).trans (same_entry w v i _ (shut w h i) (by rw [s.pin]) ?_)
  intro p
  have a := s.rate i
  rw [v.guide.speed,w.guide.speed,p] at a
  rw [s.pin] at p
  rw [p] at a
  have k := w.guide.stage.max i
  have j := v.guide.stage.max i
  split_ifs at a <;> omega

/-! A step that retained the directory has an empty edit list. The coefficient support still has to be processed. -/
section
open Archive.Wide
variable {d₀ : Reserve.Shelf} {s₀ : Finset (Fin n)} {u₁ : Shears F}
  {c : Mem F} {prev : Mem Bool} {e : Event F}

theorem no_edit (n : ℕ) : ListsAxes Reserve.blank (∅ : Finset (Fin n)) := by
  refine ⟨Reserve.blank_exact,?_⟩
  ext k
  rw [← Cue.occurs_iff]
  simp [Reserve.blank,Reserve.occurs,Log.Renew.axes]

theorem no_label (v : Look w.peel.hubs (hopBack x) w.peel.parts)
    (h : Unchanged x n) : v.relabeled ⊆ ∅ := by
  obtain ⟨q,k,r,d,m⟩ := h
  have t := d m
  rw [r] at t
  obtain ⟨_,_,f⟩ := t
  intro i a
  apply False.elim
  apply (mem_filter.mp a).2
  apply Fin.ext
  have e : markAt (contact (hopBack x)) i.val = (hopBack x).1.1.1.1.2.1 i.val :=
    f.mark i.val (i.isLt.trans_eq v.state.root.data.length.symm)
  rw [← v.pin]
  simp only [pinAt,e,ite_self,v.state.root.data.hub,Wedge.home]

theorem InDate.quiet_shows (r : InDate w old z)
    (v : Look w.peel.hubs (hopBack x) w.peel.parts)
    (f : CountsFor w A) (g : CountsFor v A') (s : ShearsFor v u₁)
    (h : Unchanged x n) :
    Archive.Wide.Shows (hopBack x) n (Archive.flags x)
      ((elapsed (hopBack x),Archive.now (hopBack x)),
      nextCards (peek old A z,elapsed x,A',u₁,Reserve.blank.1)) :=
  r.next_shows v f g s (no_edit n) (fun _ _ => by rw [(h.still v).pin])
    (fun i _ => ((h.still v).act i).symm) (no_label v h)

/-! The transcript spends linear time in the size of the edit list and the number of nonzero incoming scalars, including the case of empty lists. -/
def cardWork (b : NextTouch F) :=
  3*b.2.2.2.2.1+b.2.2.2.1.2.1.1+1

def emitNext (v : NextTouch F × Ids) :=
  cards v.1.2.2.1 v.1.2.2.2.1.1 (lastInfo v.1.1 v.1.2.1) v.2

theorem paid_emitNext {r : I → NextTouch F × Ids}
    (h : Budget T) (l : ∀ i, ((r i).2.1:ℝ) ≤ T i) :
    Paid F r (fun i => emitNext (r i)) T := by
  have q := Fixed.var (F:=F) (X:=NextTouch F × Ids)
  have u := Fixed.var (F:=F) (X:=(NextTouch F × Ids) × ℕ)
  have a := u.fst.snd.snd.get u.snd
  have b := u.fst.fst
  have g := (fixed_predict b.fst b.snd.fst a).fst
  have f := fixed_card b.snd.snd.fst b.snd.snd.snd.fst.fst a g
  have k := q.snd.fst.payTab (fixed_noCard F (NextTouch F × Ids)) f r h l
  exact (q.snd.fst.paid r h).pair k

set_option maxHeartbeats 320000 in
theorem next_cards_program (F : Type) [Field F] [DecidableEq F] :
    ∃ (p : Code F (NextTouch F) (Archive.File (Touch F))) (C : ℕ), ∀ v,
      (p.run v).1 = nextCards v ∧
      (p.run v).2 ≤ C*(v.2.2.2.2.1+v.2.2.2.1.2.1.1+1) := by
  let T := fun v : NextTouch F => (cardWork v:ℝ)
  have h : Budget T := fun _ => Nat.one_le_cast.mpr (Nat.succ_pos _)
  have q := Paid.input (F:=F) (a:=id (α:=NextTouch F)) (T:=T)
  have m := paid_stamps q.fst.snd.fst.fst.fst q.snd.snd.fst.fst.fst q.snd.snd.snd.snd h
    (fun v => Nat.cast_le.mpr (by simp only [id,cardWork]; omega))
  have d := Reserve.Strand.paid_full h m q.snd.snd.snd.fst.snd.fst
    (fun v => Nat.cast_le.mpr (by simp only [id,cardWork]; omega))
  have y : Paid F id cardIds T := d.fst
  let x := fun v : NextTouch F => (v,cardIds v)
  have l (v : NextTouch F) : ((x v).2.1:ℝ) ≤ T v :=
    Nat.cast_le.mpr ((next_size v).trans (Nat.le_succ _))
  have r : Paid F id nextCards T := (q.pair y).seq (paid_emitNext (r:=x) h l)
  obtain ⟨p,C,s⟩ := r
  refine ⟨p,C*3,fun v => ⟨(s v).1,?_⟩⟩
  have y : (p.run v).2 ≤ C*cardWork v := by
    exact_mod_cast (show ((p.run v).2:ℝ) ≤ C*(cardWork v:ℝ) from (s v).2)
  rw [Nat.mul_assoc]
  exact y.trans (Nat.mul_le_mul_left _ (by unfold cardWork;omega))

/-! Composing the first event, ordinary or skipped transitions, and the last event yields the complete transcript invariant, including the final information for all remaining cold axes. -/
section

def startRecording (b : FirstTouch F) : ArchiveState F :=
  (emptyTape F,firstCards b)

def addRecording (b : ArchiveHeader F × NextTouch F) : ArchiveState F :=
  (posted b.1,nextCards b.2)

def endRecording (b : ArchiveHeader F × LastTouch F) : ArchiveResult F :=
  (posted b.1,lastTable b.2)

namespace Recording

theorem start (f : CountsFor w A) (g : ∀ i : Fin n, c i.val = w.guide.coeff i) :
    Recording x n 0 x (startRecording (n,(thin x).2,A,c)) := by
  refine ⟨rfl,fun _ b => (Nat.not_lt_zero _ b).elim,?_⟩
  rw [Archive.Wide.incoming]
  exact first_shows f g

variable {q : ArchiveState F} (h : Recording old n i x q) (r : InDate w old z)
include h r

theorem step (v : Look w.peel.hubs (hopBack x) w.peel.parts)
    (f : CountsFor w A) (g : CountsFor v A') (s : ShearsFor v u₁)
    (p : ListsAxes d₀ s₀) (e : ∀ i ∉ s₀, w.guide.stage.pin i = v.guide.stage.pin i)
    (l : ∀ i ∉ s₀, w.guide.active i ↔ v.guide.active i) (b : v.relabeled ⊆ s₀) :
    Recording old n (i+1) (hopBack x)
      (addRecording (envelope i x q,peek old A z,elapsed x,A',u₁,d₀.1)) :=
  h.push (r.next_shows v f g s p e l b)

theorem skip (v : Look w.peel.hubs (hopBack x) w.peel.parts)
    (f : CountsFor w A) (g : CountsFor v A') (s : ShearsFor v u₁)
    (a : Unchanged x n) :
    Recording old n (i+1) (hopBack x)
      (addRecording (envelope i x q,peek old A z,elapsed x,A',u₁,Reserve.blank.1)) :=
  h.push (r.quiet_shows v f g s a)

theorem finish (f : CountsFor w A) :
    let v := endRecording (envelope i x q,n,peek old A z,elapsed x)
    Archive.Wide.Realized v.1 old n (i+1) v.2 :=
  h.complete (r.last_eq f)

end Recording

theorem first_size (u : FirstTouch F) : tapeSize 0 (startRecording u) = u.1+1 := by
  change recordCost (emptyTape F) 0 + (u.1+1) = _
  simp [recordCost]

theorem add_size (u : ArchiveHeader F) (v : NextTouch F) :
    tapeSize (u.1+1) (addRecording (u,v)) ≤ tapeSize u.1 u.2.2 + cardWork v := by
  unfold tapeSize addRecording
  simp only [posted_size]
  exact Nat.add_le_add_left (Nat.add_le_add_right (next_size v) 1) _

theorem end_size (u : ArchiveHeader F) (v : LastTouch F) :
    recordCost (endRecording (u,v)).1 (u.1+1) = tapeSize u.1 u.2.2 :=
  posted_size u

end

/-! The next transcript record can be produced independently of the next touch list. Pairing the two computations charges the sum of their running times. -/
theorem start_recording_program (F : Type) [Field F] [DecidableEq F] :
    ∃ (p : Code F (FirstTouch F) (ArchiveState F)) (C : ℕ), ∀ v,
      (p.run v).1 = startRecording v ∧ (p.run v).2 ≤ C*(v.1+1) := by
  obtain ⟨K,b,t⟩ := fixed_emptyTape F (FirstTouch F)
  obtain ⟨p,C,h⟩ := first_cards_program F
  refine ⟨b.pair p,K+C,fun v => ?_⟩
  simp only [Code.run,(h v).1,(t v).1,Nat.add_mul]
  exact ⟨rfl,Nat.add_le_add ((t _).2.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))) (h v).2⟩

theorem add_recording_program (F : Type) [Field F] [DecidableEq F] :
    ∃ (p : Code F (ArchiveHeader F × NextTouch F) (ArchiveState F)) (C : ℕ), ∀ v,
      (p.run v).1 = addRecording v ∧
      (p.run v).2 ≤ C*(v.2.2.2.2.2.1 + v.2.2.2.2.1.2.1.1 + 1) := by
  obtain ⟨K,b,t⟩ := fixed_posted (Fixed.left (F:=F) (X:=ArchiveHeader F) (Y:=NextTouch F))
  obtain ⟨p,C,h⟩ := next_cards_program F
  refine ⟨b.pair (.seq .snd p),K+C,fun v => ?_⟩
  simp only [Code.run,(h v.2).1,(t v).1,Nat.add_mul,zero_add]
  exact ⟨rfl,Nat.add_le_add ((t _).2.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))) (h _).2⟩

theorem end_recording_program (F : Type) [Field F] [DecidableEq F] :
    ∃ (p : Code F (ArchiveHeader F × LastTouch F) (ArchiveResult F)) (C : ℕ), ∀ v,
      (p.run v).1 = endRecording v ∧ (p.run v).2 ≤ C*(v.2.1+1) := by
  obtain ⟨K,b,t⟩ := fixed_posted (Fixed.left (F:=F) (X:=ArchiveHeader F) (Y:=LastTouch F))
  obtain ⟨p,C,h⟩ := last_table_program F
  refine ⟨b.pair (.seq .snd p),K+C,fun v => ?_⟩
  simp only [Code.run,(h v.2).1,(t v).1,Nat.add_mul,zero_add]
  exact ⟨rfl,Nat.add_le_add ((t _).2.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))) (h _).2⟩

/-! The decrease of the axis reserve pays for the next injected scalars and the opening roots together. Three further copies of the controller budget pay for the three lists of potentially edited keys. -/
section
open Phys.Reader.Collect Phys.Bands
variable {S cost N s d₁ : ℕ}

def archiveReserve (w : Look R x P) (S : ℕ) :=
  4*(axisReserve w + w.dueSum*S)

theorem axes_drop (v : Look w.peel.hubs (hopBack x) w.peel.parts)
    (h : Ordered n x) (s : ShearsFor v u₁) :
    w.openingRoots.card + u₁.2.1.1 + axisReserve v ≤ axisReserve w := by
  obtain ⟨⟨_,g⟩,⟨f⟩⟩ := available_proof w
  have a := split_reserve v g h f
  have b := w.pay_injected v h
  have c := v.total_bound
  rw [s.2.length]
  unfold axisReserve
  rw [show (hopBack x).1.1.1.1.1.2 = x.1.1.1.1.1.2 from rfl] at c ⊢
  omega

theorem archive_charge (v : Look w.peel.hubs (hopBack x) w.peel.parts)
    (h : Ordered n x) (s : ShearsFor v u₁) (b : roots.1 ≤ w.openingRoots.card)
    (e : d.1+1 + (axisReserve v + v.dueSum*S) ≤ axisReserve w + w.dueSum*S + cost) :
    (roots.1+3*d.1+u₁.2.1.1+1) + archiveReserve v S ≤ archiveReserve w S + 3*cost := by
  have a := axes_drop v h s
  have y := Nat.mul_le_mul_right S ((Nat.le_add_right ..).trans (w.pay_roots v))
  unfold archiveReserve
  omega

theorem quiet_charge (v : Look w.peel.hubs (hopBack x) w.peel.parts)
    (h : Ordered n x) (s : ShearsFor v u₁) (S : ℕ) :
    (u₁.2.1.1+1) + archiveReserve v S ≤ archiveReserve w S + 1 := by
  have a := axes_drop v h s
  have y := Nat.mul_le_mul_right S ((Nat.le_add_right ..).trans (w.pay_roots v))
  unfold archiveReserve
  omega

theorem Bounds.archive (h : Bounds x n k d₁ m N s) (w : Look R x P) :
    archiveReserve w (unitPrice n (scanHeight n k) (2*s)) ≤
      3360000800*totalWork m N s := by
  have b := (axis_cap w).trans (h.transfer h.axis)
  have v : w.dueSum ≤ dueCap x n := w.due_sum_bound
  have a := (Nat.mul_le_mul_right _ v).trans h.due_work
  unfold archiveReserve
  omega

end

/-! One online state retains the clock, full earlier events and the touch list for the interval in progress. The current duration is provided at the end of that interval. -/
section
open Phys.Reader.Collect
variable {S cost N s d₁ : ℕ}

abbrev Ledger (F : Type) := Calendar × ArchiveState F
abbrev LedgerIn (F : Type) :=
  (ℕ × ℕ × ℕ) × Data F × Mem (Pile F) × PriceIndex × Ledger F
abbrev LedgerNext (F : Type) := LedgerIn F × PriceIndex × Shears F
abbrev LedgerUpdate (F : Type) := LedgerNext F × Ids × Ids

structure Maintains (w : Look R x P) (old : Cabinet F) (i : ℕ) (q : Ledger F) : Prop where
  dates : InDate w old q.1
  history : Recording old n i x q.2

def ledgerAt (n i : ℕ) (x old : Cabinet F) (a : PriceIndex) (q : Ledger F) : LedgerIn F :=
  ((n,i,elapsed x),Archive.now x,(thin old).2,a,q)

def ledgerReader (v : LedgerIn F) : ReaderIn F :=
  (v.2.2.1,v.2.2.2.1,v.2.2.2.2.1)

def ledgerHeader (v : LedgerIn F) : ArchiveHeader F :=
  (v.1.2.1,(v.1.2.2,v.2.1),v.2.2.2.2.2)

def dateArgs (v : LedgerUpdate F) : TransferIn F :=
  (v.1.1.1.1,ledgerReader v.1.1,v.1.2.1,v.1.1.1.2.2,v.2)

def touchArgs (v : LedgerNext F) (d : Ids) : ArchiveHeader F × NextTouch F :=
  (ledgerHeader v.1,ledgerReader v.1,v.1.1.2.2,v.2.1,v.2.2,d)

def lastArgs (v : LedgerIn F) : ArchiveHeader F × LastTouch F :=
  (ledgerHeader v,v.1.1,ledgerReader v,v.1.2.2)

def beginLedger (v : FirstTouch F) : Ledger F :=
  (beginDates (v.1,v.2.1,v.2.2.1),startRecording v)

def moveLedger (v : LedgerUpdate F) : Ledger F :=
  (advanceDates (dateArgs v),addRecording (touchArgs v.1 v.2.2))

def skipLedger (v : LedgerNext F) : Ledger F :=
  (tickDates v.1.2.2.2.2.1 v.1.1.2.2,addRecording (touchArgs v Reserve.blank.1))

def endLedger (v : LedgerIn F) := endRecording (lastArgs v)

def editUnits (v : LedgerUpdate F) :=
  v.2.1.1+3*v.2.2.1+v.1.2.2.2.1.1+1

def quietUnits (v : LedgerNext F) := v.2.2.2.1.1+1

def editPrice (v : LedgerUpdate F) := editUnits v * logFactor v.1.1.1.1

end

end

end NR53.Front.Look.ScanEnv.Initial
