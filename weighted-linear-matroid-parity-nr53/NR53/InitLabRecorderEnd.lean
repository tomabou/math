import NR53.InitLabLedger
import NR53.InitLabMaintain

/-! The same old indices, timestamp and original stacks feed both routines. Constructing their arguments takes constant time. -/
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
open Archive.Wide
variable {d₀ : Reserve.Shelf} {s₀ : Finset (Fin n)} {u₁ : Shears F}
  {c : Mem F} {prev : Mem Bool} {e : Event F}
open Phys.Reader.Collect Phys.Bands
variable {S cost N s d₁ : ℕ}
variable {q : Ledger F}

theorem fixed_ledgerReader {v : X → LedgerIn F} (u : Fixed F v) :
    Fixed F (fun x => ledgerReader (v x)) :=
  u.snd.snd.fst.pair (u.snd.snd.snd.fst.pair u.snd.snd.snd.snd.fst)

theorem fixed_ledgerHeader {v : X → LedgerIn F} (u : Fixed F v) :
    Fixed F (fun x => ledgerHeader (v x)) :=
  u.fst.snd.fst.pair ((u.fst.snd.snd.pair u.snd.fst).pair u.snd.snd.snd.snd.snd)

theorem fixed_dateArgs (F : Type) [Field F] [DecidableEq F] :
    Fixed F (dateArgs (F:=F)) := by
  have u := Fixed.var (F:=F) (X:=LedgerUpdate F)
  have v := u.fst.fst
  exact v.fst.fst.pair ((fixed_ledgerReader v).pair
    (u.fst.snd.fst.pair (v.fst.snd.snd.pair u.snd)))

theorem fixed_touchArgs {v : X → LedgerNext F} {d : X → Ids}
    (u : Fixed F v) (b : Fixed F d) :
    Fixed F (fun x => touchArgs (v x) (d x)) :=
  (fixed_ledgerHeader u.fst).pair ((fixed_ledgerReader u.fst).pair
    (u.fst.fst.snd.snd.pair (u.snd.fst.pair (u.snd.snd.pair b))))

theorem fixed_lastArgs (F : Type) [Field F] [DecidableEq F] :
    Fixed F (lastArgs (F:=F)) := by
  have u := Fixed.var (F:=F) (X:=LedgerIn F)
  exact (fixed_ledgerHeader u).pair (u.fst.fst.pair ((fixed_ledgerReader u).pair u.fst.snd.snd))

/-! Both dense passes have uniform bounds. The first builds all nonempty root deadlines, while the last commits a single pending entry and the final cold headers. -/
theorem setup_add (K C : ℕ) {g b : ℕ} (u : 0 < b) (e : g ≤ b) :
    K+C*g ≤ (K+C)*b := by
  rw [Nat.add_mul]
  exact Nat.add_le_add (Nat.le_mul_of_pos_right _ u) (Nat.mul_le_mul_left _ e)

theorem begin_ledger_program (F : Type) [Field F] [DecidableEq F] :
    ∃ K, Computes F (beginLedger (F:=F)) (fun v => K*((v.1+1)*logFactor v.1)) := by
  have q := Fixed.var (F:=F) (X:=FirstTouch F)
  obtain ⟨K,f⟩ := q.fst.pair (q.snd.fst.pair q.snd.snd.fst)
  obtain ⟨a,M,l⟩ := begin_dates_program F
  obtain ⟨b,C,r⟩ := start_recording_program F
  have d : Computes F (beginDates (F:=F)) (fun v => M*((v.1+1)*logFactor v.1)) := ⟨a,l⟩
  have p : Computes F (startRecording (F:=F)) (fun v => C*(v.1+1)) := ⟨b,r⟩
  refine ⟨K+M+C,((f.seq d).pair p).mono ?_⟩
  intro v
  rw [Nat.add_mul (K+M) C]
  exact Nat.add_le_add (setup_add K M (Nat.mul_pos (Nat.succ_pos _) (logFactor_pos _)) le_rfl)
    (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (logFactor_pos _)))

theorem end_ledger_program (F : Type) [Field F] [DecidableEq F] :
    ∃ K, Computes F (endLedger (F:=F)) (fun v => K*(v.1.1+1)) := by
  obtain ⟨K,f⟩ := fixed_lastArgs F
  obtain ⟨b,C,r⟩ := end_recording_program F
  have p : Computes F (endRecording (F:=F)) (fun v => C*(v.2.1+1)) := ⟨b,r⟩
  exact ⟨K+C,(f.seq p).mono fun _ => setup_add K C (Nat.succ_pos _) le_rfl⟩

/-! A full update touches two sparse lists and repairs the affected paths. A retained partition uses the timer increment and an empty edit list even for large input widths. -/
theorem move_ledger_program (F : Type) [Field F] [DecidableEq F] :
    ∃ K, Computes F (moveLedger (F:=F)) (fun v => K*editPrice v) := by
  have u := Fixed.var (F:=F) (X:=LedgerUpdate F)
  obtain ⟨L,r⟩ := fixed_dateArgs F
  obtain ⟨K,f⟩ := fixed_touchArgs u.fst u.snd.snd
  obtain ⟨a,M,l⟩ := advance_dates_program F
  obtain ⟨b,C,y⟩ := add_recording_program F
  have d : Computes F (advanceDates (F:=F))
      (fun v => M*((v.2.2.2.2.2.1+v.2.2.2.2.1.1+1)*logFactor v.1)) := ⟨a,l⟩
  have p : Computes F (addRecording (F:=F))
      (fun v => C*(v.2.2.2.2.2.1+v.2.2.2.2.1.2.1.1+1)) := ⟨b,y⟩
  refine ⟨(L+M)+(K+C),((r.seq d).pair (f.seq p)).mono ?_⟩
  intro v
  have h : 0 < editPrice v := Nat.mul_pos (Nat.succ_pos _) (logFactor_pos _)
  rw [Nat.add_mul (L+M) (K+C)]
  refine Nat.add_le_add (setup_add L M h ?_) (setup_add K C h ?_)
  · change (v.2.2.1+v.2.1.1+1)*logFactor v.1.1.1.1 ≤ editPrice v
    exact Nat.mul_le_mul_right _ (by unfold editUnits;omega)
  change v.2.2.1+v.1.2.2.2.1.1+1 ≤ editPrice v
  refine le_trans ?_ (Nat.le_mul_of_pos_right (editUnits v) (logFactor_pos _))
  unfold editUnits
  omega

theorem skip_ledger_program (F : Type) [Field F] [DecidableEq F] :
    ∃ K, Computes F (skipLedger (F:=F)) (fun v => K*quietUnits v) := by
  have u := Fixed.var (F:=F) (X:=LedgerNext F)
  obtain ⟨L,r⟩ := fixed_tickDates u.fst.snd.snd.snd.snd.fst u.fst.fst.snd.snd
  obtain ⟨K,f⟩ := fixed_touchArgs u Reserve.fixed_blank.fst
  obtain ⟨b,C,y⟩ := add_recording_program F
  have p : Computes F (addRecording (F:=F))
      (fun v => C*(v.2.2.2.2.2.1+v.2.2.2.2.1.2.1.1+1)) := ⟨b,y⟩
  refine ⟨L+(K+C),(r.pair (f.seq p)).mono ?_⟩
  intro v
  have h : 0 < quietUnits v := Nat.succ_pos _
  rw [Nat.add_mul L (K+C)]
  exact Nat.add_le_add (Nat.le_mul_of_pos_right _ h)
    (setup_add K C h (by simp [touchArgs,Reserve.blank,quietUnits]))

/-! The recorder consists of six fixed pieces of code. Both semantic outputs and charges are extracted from the corresponding run, using a uniform constant for all pieces. -/
structure Recorder (F : Type) [Field F] [DecidableEq F] where
  first : Code F (FirstTouch F) (Ledger F)
  step : Code F (LedgerUpdate F) (Ledger F)
  skip : Code F (LedgerNext F) (Ledger F)
  finish : Code F (LedgerIn F) (ArchiveResult F)
  deadline : Code F QueryIn ℕ
  roots : Code F QueryIn Ids
  C : ℕ
  pos : 0 < C
  begin_ok : ∀ v, (first.run v).1 = beginLedger v ∧
    (first.run v).2 ≤ C*((v.1+1)*logFactor v.1)
  step_ok : ∀ v, (step.run v).1 = moveLedger v ∧ (step.run v).2 ≤ C*editPrice v
  skip_ok : ∀ v, (skip.run v).1 = skipLedger v ∧ (skip.run v).2 ≤ C*quietUnits v
  end_ok : ∀ v, (finish.run v).1 = endLedger v ∧ (finish.run v).2 ≤ C*(v.1.1+1)
  timer_ok : ∀ v, (deadline.run v).1 = nextTime v ∧ (deadline.run v).2 ≤ C*logFactor v.1
  roots_ok : ∀ v, (roots.run v).1 = rootsAt v ∧ (roots.run v).2 ≤ C*Draw.fee (query v)

theorem recorder_exists (F : Type) [Field F] [DecidableEq F] :
    Nonempty (Recorder F) := by
  obtain ⟨A,a,h₁⟩ := begin_ledger_program F
  obtain ⟨B,b,h₂⟩ := move_ledger_program F
  obtain ⟨D,d,h₃⟩ := skip_ledger_program F
  obtain ⟨E,e,h₄⟩ := end_ledger_program F
  obtain ⟨f,G,h₅⟩ := deadline_program F
  obtain ⟨g,H,h₆⟩ := Draw.take_program F
  let C := A+B+D+E+G+H+1
  refine ⟨⟨a,b,d,e,f,readCode g,C,Nat.succ_pos _,?_,?_,?_,?_,?_,?_⟩⟩
  · exact fun v => ⟨(h₁ v).1,(h₁ v).2.trans (Nat.mul_le_mul_right _ (by unfold C;omega))⟩
  · exact fun v => ⟨(h₂ v).1,(h₂ v).2.trans (Nat.mul_le_mul_right _ (by unfold C;omega))⟩
  · exact fun v => ⟨(h₃ v).1,(h₃ v).2.trans (Nat.mul_le_mul_right _ (by unfold C;omega))⟩
  · exact fun v => ⟨(h₄ v).1,(h₄ v).2.trans (Nat.mul_le_mul_right _ (by unfold C;omega))⟩
  · exact fun v => ⟨(h₅ v).1,(h₅ v).2.trans (Nat.mul_le_mul_right _ (by unfold C;omega))⟩
  intro v
  rw [read_run]
  refine ⟨(h₆ _).1,?_⟩
  have u : 0 < Draw.fee (query v) := Nat.mul_pos (Nat.succ_pos _) (logFactor_pos _)
  exact ((Nat.add_le_add_left (h₆ _).2 _).trans (setup_add 1 H u le_rfl)).trans
    (Nat.mul_le_mul_right _ (by unfold C;omega))

/-! The clock returns the actual minimum deadline. Its extraction procedure lists precisely the roots that open, without duplicate or padded entries. -/
namespace Recorder

section
variable (p : Recorder F)

include p

theorem earliest (r : InDate w old z) :
    let a := p.deadline.run (n,leftTime x,z)
    a.1 = Alarm.deadline (armed x) ∧ a.2 ≤ p.C*logFactor n :=
  ⟨(p.timer_ok _).1.trans r.earliest,(p.timer_ok _).2⟩

theorem listed (r : InDate w old z) :
    let a := p.roots.run (n,elapsed x,z)
    Log.Listed a.1 w.openingRoots ∧ a.1.1 = w.openingRoots.card ∧
    a.2 ≤ p.C*((w.openingRoots.card+1)*logFactor n) := by
  have b := p.roots_ok (n,elapsed x,z)
  have h : Draw.fee (query (n,elapsed x,z)) = (w.openingRoots.card+1)*logFactor n := by
    simp only [Draw.fee,Draw.required,query,r.how_many]
  rw [h] at b
  dsimp only
  rw [b.1]
  exact ⟨r.listed.1,r.listed.2,b.2⟩

end

/-! At every stop the remaining credit covers both the transcript accumulated so far and future decreases of the edit budget. The same bound pays both queries and the state update. -/
section

def rate (p : Recorder F) (n : ℕ) := 3*p.C*logFactor n+1

def fund (p : Recorder F) (w : Look R x P) (S i : ℕ) (q : Ledger F) :=
  tapeSize i q.2 + p.rate n * archiveReserve w S

def queryTime (p : Recorder F) (n : ℕ) (x : Cabinet F) (z : Calendar) :=
  (p.deadline.run (n,leftTime x,z)).2 + (p.roots.run (n,elapsed x,z)).2

variable (p : Recorder F)
include p

theorem rate_mul (n a : ℕ) :
    p.rate n * a = 3*(p.C*(a*logFactor n))+a := by unfold rate;ring

theorem rate_le {N : ℕ} (h : n ≤ N) : p.rate n ≤ (3*p.C+1)*logFactor N := by
  have t := Nat.mul_le_mul_left (3*p.C) (logFactor_mono h)
  have l := logFactor_pos N
  rw [Nat.add_mul,one_mul]
  unfold rate
  omega

theorem pay {u a b t r r' cost : ℕ} (h : InDate w old z)
    (g : w.openingRoots.card+1 ≤ u)
    (e : t ≤ p.C*(u*logFactor n)) (f : b ≤ a+u) (l : u+r' ≤ r+cost) :
    p.queryTime n x z + t + (b + p.rate n * r') ≤ a + p.rate n * r + p.rate n * cost := by
  have y := ((p.listed h).2.2).trans
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ g))
  have j := ((p.earliest h).2).trans
    (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (lt_of_lt_of_le (Nat.succ_pos _) g)))
  have k := Nat.mul_le_mul_left (p.rate n) l
  rw [Nat.mul_add,Nat.mul_add,p.rate_mul n u] at k
  unfold queryTime
  omega

theorem initialized (f : CountsFor w A) (g : ∀ j : Fin n, c j.val = w.guide.coeff j)
    (S : ℕ) :
    let v := p.first.run (n,(thin x).2,A,c)
    Maintains w x 0 v.1 ∧ v.2 + p.fund w S 0 v.1 ≤
      p.rate n * ((n+1) + archiveReserve w S) := by
  let b : FirstTouch F := (n,(thin x).2,A,c)
  change Maintains w x 0 (p.first.run b).1 ∧ _
  have j := p.begin_ok b
  refine ⟨j.1.symm ▸ Maintains.start f g,?_⟩
  have a : (p.first.run b).2 ≤ p.C*((n+1)*logFactor n) := j.2
  change (p.first.run b).2 + p.fund w S 0 (p.first.run b).1 ≤ _
  rw [j.1,fund,begin_size,Nat.mul_add,p.rate_mul n (n+1)]
  change (p.first.run b).2 + (n+1+p.rate n * archiveReserve w S) ≤ _
  omega

end

/-! For a genuine revision, the query charges, sparse writes and transcript enlargement are all covered by the current potential and three times the controller's charge in units of the recorder rate. -/
section
variable (p : Recorder F)

section

include p

theorem moved (h : Maintains w old i q)
    (v : Look w.peel.hubs (hopBack x) w.peel.parts)
    (f : CountsFor w A) (g : CountsFor v A') (s : ShearsFor v u₁)
    (j : ListsAxes d₀ s₀) (e : ∀ i ∉ s₀, w.guide.stage.pin i = v.guide.stage.pin i)
    (l : ∀ i ∉ s₀, w.guide.active i ↔ v.guide.active i) (b : v.relabeled ⊆ s₀)
    (a : Log.Listed roots w.openingRoots) (y : roots.1 ≤ w.openingRoots.card)
    (o : Ordered n x)
    (c : d₀.1.1+1 + (axisReserve v + v.dueSum*S) ≤ axisReserve w + w.dueSum*S + cost) :
    let z := p.step.run ((ledgerAt n i x old A q,A',u₁),roots,d₀.1)
    Maintains v old (i+1) z.1 ∧
    p.queryTime n x q.1 + z.2 + p.fund v S (i+1) z.1 ≤ p.fund w S i q + p.rate n*(3*cost) := by
  let J : LedgerUpdate F := ((ledgerAt n i x old A q,A',u₁),roots,d₀.1)
  let u := w.openingRoots.card + 3*d₀.1.1 + u₁.2.1.1 + 1
  have k := p.step_ok J
  have r : editUnits J ≤ u := by
    change roots.1 + 3*d₀.1.1 + u₁.2.1.1 + 1 ≤ _
    unfold u
    omega
  have t : (p.step.run J).2 ≤ p.C*(u*logFactor n) :=
    k.2.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ r))
  have w' : u + archiveReserve v S ≤ archiveReserve w S + 3*cost :=
    archive_charge (roots:=(w.openingRoots.card,fun _ => 0)) (d:=d₀.1) v o s le_rfl c
  have e' : tapeSize (i+1) (moveLedger J).2 ≤ tapeSize i q.2 + u :=
    (edit_size J).trans (Nat.add_le_add_left r _)
  dsimp only
  rw [show (p.step.run ((ledgerAt n i x old A q,A',u₁),roots,d₀.1)).1 = _ from k.1]
  exact ⟨h.step v f g s j e l b a y,p.pay h.dates (by unfold u;omega) t e' w'⟩

end

/-! When the partition is retained the cost of the pending touch list depends only on the next injection count. Even a query that explicitly checks the empty opening list is included. -/
section

include p

theorem retained (h : Maintains w old i q)
    (v : Look w.peel.hubs (hopBack x) w.peel.parts)
    (f : CountsFor w A) (g : CountsFor v A') (s : ShearsFor v u₁)
    (a : Unchanged x n) (o : Ordered n x) (S : ℕ) :
    let z := p.skip.run (ledgerAt n i x old A q,A',u₁)
    Maintains v old (i+1) z.1 ∧
    p.queryTime n x q.1 + z.2 + p.fund v S (i+1) z.1 ≤ p.fund w S i q + p.rate n := by
  let J : LedgerNext F := (ledgerAt n i x old A q,A',u₁)
  have k := p.skip_ok J
  have d : w.openingRoots = ∅ := eq_empty_iff_forall_notMem.mpr (shut w a)
  have u : w.openingRoots.card+1 ≤ quietUnits J := by rw [d];simp [quietUnits]
  have t : (p.skip.run J).2 ≤ p.C*(quietUnits J*logFactor n) :=
    k.2.trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (logFactor_pos _)))
  have j := p.pay h.dates u t (skip_size J) (quiet_charge v o s S)
  rw [Nat.mul_one] at j
  dsimp only
  rw [show (p.skip.run (ledgerAt n i x old A q,A',u₁)).1 = _ from k.1]
  exact ⟨h.skip v f g s a,j⟩

end

/-! At the physical input size, the first pass and the full credit for the future transcript are bounded by the same volume as the controller, times one logarithmic factor. -/
section

include p

theorem first_bound (h : Bounds x n k d₁ m N s) (w : Look R x P) :
    p.rate n * ((n+1) + archiveReserve w (unitPrice n (scanHeight n k) (2*s))) ≤
      ((3*p.C+1)*3360000801) * (totalWork m N s * logFactor N) := by
  have a : n+1 ≤ totalWork m N s :=
    h.axes.trans (h.tall.trans ((base_volume ..).trans h.volume_le))
  have b := h.archive w
  have u : n+1+archiveReserve w (unitPrice n (scanHeight n k) (2*s)) ≤
      3360000801*totalWork m N s := by omega
  exact (Nat.mul_le_mul (p.rate_le h.wide) u).trans_eq (by ring)

theorem launched (h : Bounds x n k d₁ m N s)
    (f : CountsFor w A) (g : ∀ j : Fin n, c j.val = w.guide.coeff j) :
    let v := p.first.run (n,(thin x).2,A,c)
    Maintains w x 0 v.1 ∧
      v.2 + p.fund w (unitPrice n (scanHeight n k) (2*s)) 0 v.1 ≤
        ((3*p.C+1)*3360000801) * (totalWork m N s * logFactor N) :=
  (p.initialized f g _).imp_right (fun t => t.trans (p.first_bound h w))

end

/-! The terminal event releases the reserved transcript charge. Its receipt is valid for all steps, including the final heights and lengths needed by the stack reconstruction. -/
section

include p

theorem completed (h : Maintains w old i q) (f : CountsFor w A) (S : ℕ) :
    let z := p.finish.run (ledgerAt n i x old A q)
    Archive.Wide.Realized z.1.1 old n (i+1) z.1.2 ∧
    p.queryTime n x q.1 + z.2 + recordCost z.1.1 (i+1) ≤ p.fund w S i q + p.rate n*(n+1) := by
  let J := ledgerAt n i x old A q
  have k := p.end_ok J
  have u : w.openingRoots.card+1 ≤ n+1 := Nat.succ_le_succ
    (by simpa only [Fintype.card_fin] using card_le_univ w.openingRoots)
  have t : (p.finish.run J).2 ≤ p.C*((n+1)*logFactor n) :=
    k.2.trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (logFactor_pos _)))
  have d : recordCost (endLedger J).1 (i+1) ≤ tapeSize i q.2 + (n+1) :=
    (finish_size J).le.trans (Nat.le_add_right ..)
  have j := p.pay (r:=archiveReserve w S) (r':=0) (cost:=n+1) h.dates u t d (by omega)
  rw [Nat.mul_zero,add_zero] at j
  dsimp only
  rw [show (p.finish.run (ledgerAt n i x old A q)).1 = _ from k.1]
  exact ⟨h.finish f,j⟩

end

end

end Recorder

end NR53.Front.Look.ScanEnv.Initial
