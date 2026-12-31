import NR53.TieLabFeedFront

/-! Build all inputs to the component procedure including the paid calculation of the fresh marks. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Renew.Feed
open Finset Phase Packing Substitute.Pool Ordinary
open NR53.Interval
open Recovery.Extract
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {k : ℕ} {δ : ℝ} {d : Reader F} {r p h u t : ℕ}
variable {a : Settings} {s y : State F}
  {A : Mat F a.1.1 a.1.2} {w : Fin a.1.2 → ℤ} {L : Prices a.1.1 h}
open NR53.Interval.Restarting
variable {c : Fin a.1.2 → ℤ} {n N : ℕ}
open Repair.Actual Phys.Uncut Phys.Uncut.Timeline.Track
variable {issuer : Issuer F} {solver : Sparse.Input F → Sparse.Stage F}
  {E : ℕ} {z : Data F}
open Restart Refill Postorder.Split Contacts.Remap Restitch
variable {T : I → ℝ} {Q : I → ℕ} {m : I → Sheet F} {b : I → Raise.Done F}
  {x : I → Data F} {Y : Sheet F} {out : Raise.Done F}

structure Pre (z : Data F) (δ T : ℝ) : Prop where
  archive : PreFee (frame z.1 z.2) δ T
  pairs : (z.1.1.2:ℝ) ≤ T

theorem incoming (e : needed (exactSurvey F) z) : Backed (frame z.1 z.2) ∧
    runsReady (frame z.1 z.2).1 := by
  obtain ⟨⟨_,_,_,_,_,q⟩,_⟩ := e
  have m : Masks z.2.1 (selected z.1 z.2) (live z.1 z.2) :=
    ⟨fun _ => chosen_iff.symm,fun _ => chosen_iff.symm⟩
  exact ⟨Restart.backed q.full q.ordered m (.refl q.valid.basis) q.sums,q.full.reader_ready q.sums⟩

theorem paid_task (h : 0 < δ) (e : ∀ i, needed (exactSurvey F) (x i))
    (r : ∀ i, Pre (x i) δ (T i)) :
    Paid F (fun i => flatten (x i)) (fun i => task (x i).1 (x i).2) T := by
  have w : Budget T := fun i => (r i).archive.min
  have f := fixed_bare.paid (fun i => flatten (x i)) w
  have z := f.seq (fixed_frame.paid _ w)
  have p := z.seq (paid_press_map (m:=fun i => frame (x i).1 (x i).2) h
    (fun i => (incoming (e i)).1) (fun i => (incoming (e i)).2) (fun i => (r i).archive))
  have j := f.seq (pay_fresh w (fun i => (r i).pairs) (fun i => (bare (flatten (x i))).2))
  have c := Fixed.var (F:=F) (X:=Data F)
  have t := f.thenFixed (((c.fst.snd.fst.fst.seq (fixed_power 4)).inc (.num 2))) w
  have d := z.fst.fst.fst.fst
  have a := d.fst.pair (f.fst.fst.snd.pair t)
  have u := z.snd.fst.snd.fst.pair (f.fst.snd.snd.fst.pair (j.pair p.fst.fst.snd))
  exact a.pair ((u.pair d.snd.fst).pair (p.fst.fst.fst.pair (p.fst.snd.pair p.snd)))

/-! Keep precisely the slot library input and the visible surface that the next scan can inspect. -/
def hand (y : Sheet F) (o : Raise.Done F) := (profile y o,repaired y o)
def cache (y : Sheet F) (o : Raise.Done F) := Fast.ready (hand y o)
def station (y : Sheet F) (o : Raise.Done F) : Slim.Start F :=
  (cache y o,y.2.1.1.1,(repaired y o).2.1.1)

def PostOK (y : Sheet F) (o : Raise.Done F) :=
  Runs.Short.Sound (profile y o).1.1 (profile y o).2.1 (profile y o).2.2

theorem PostOK.good (g : PostOK Y out) :
    Fast.Good (Fast.parts (hand Y out)).1 (Fast.parts (hand Y out)).2 :=
  Fast.source (y:=copy (receive Y out)) g

theorem fit_after (issuer : Issuer F) (g : Forest.Solves solver)
    (q : InView (exactSurvey F) a s N A (markedCost c (marked a)) L)
    (v : observeNow a s = true) :
    Slim.Fits (station (frame a s) ((task a s).done solver)) := by
  have t := posted issuer g q v
  have z : PostOK (frame a s) ((task a s).done solver) := t.sound
  exact ⟨rfl,z.good,Slim.nested_at (y:=copy (receive _ _)) t.sound,
    t.valid.root_facts t.rank.priority,t.valid.legal.2,t.valid.legal.1⟩

theorem access (g : Slim.Fits (station Y out)) (r p : ℕ) (l : Answer) (w : ℕ × ℕ × Bool) :
    Window.Access (requestAt (result Y out).1.1 (result Y out).2 r p l w) (station Y out) :=
  ⟨g,rfl,rfl,rfl⟩

/-! Form the fast physical cache using the interval table returned by the repricer. -/
section

structure PostFee (y : Sheet F) (o : Raise.Done F) (δ T : ℝ) : Prop where
  dispatch : linear (receive y o).1 ≤ T
  rebuild : reconstruction (9/4+δ) (profile y o).1.1 (profile y o).2.1 ≤ T

namespace PostFee
variable {t : ℝ} (f : PostFee Y out δ t)
include f

theorem tape (h : 0 < δ) :
    Runs.Short.tapeTime (profile Y out).1.1 (profile Y out).2.1 ≤ t :=
  (room_reconstruct (by linarith : (2:ℝ) ≤ 9/4+δ) _ _).2.1.trans f.rebuild

theorem min (h : 0 < δ) : 1 ≤ t :=
  (room_reconstruct (by linarith : (2:ℝ) ≤ 9/4+δ) _ _).2.2.2.trans f.rebuild

theorem visit (h : 0 < δ) : Fast.visit (repaired Y out).1 ≤ t :=
  (Fast.time_room (Fast.parts (hand Y out))).2.1.trans
    ((Fast.time_le (profile Y out)).trans ((Runs.Short.tape_room _ _).2.1.trans (f.tape h)))

end PostFee

theorem paid_hand (h : 0 < δ) (g : ∀ i, PostOK (m i) (b i))
    (f : ∀ i, PostFee (m i) (b i) δ (T i)) :
    Paid F (fun i => (m i,b i)) (fun i => hand (m i) (b i)) T := by
  let z := fun i => (m i,b i)
  have p := Paid.input (F:=F) (a:=z) (T:=T)
  have t := (p.fst.pair (p.snd.fst.pair p.snd.snd.fst)).thenFixed fixed_dispatch
    (fun i => (f i).min h)
  have u := t.seq ((pay_copy _).mono (fun i => (f i).dispatch))
  have v : Paid F z (fun i => profile (m i) (b i)) T := u.pair p.snd.snd.snd
  exact v.pair (v.seq ((paid_joint (square_product F δ h) (by linarith)
    (fun i => profile (m i) (b i)) g).mono (fun i => (f i).rebuild)))

end

/-! Pay for copying all strict tower data and for the reserve on every delayed read. -/
set_option maxHeartbeats 1500000 in
theorem paced_station (h : 0 < δ) (g : ∀ i, PostOK (m i) (b i))
    (f : ∀ i, PostFee (m i) (b i) δ (T i))
    (l : ∀ i, logFactor (b i).2.2.1.1 ≤ Q i) :
    Paced F (fun i => (m i,b i))
      (fun i => ((result (m i) (b i)).1,station (m i) (b i))) T Q := by
  let z := fun i => (m i,b i)
  have w : Budget T := fun i => (f i).min h
  have p := paid_hand h g f
  have y := p.snd
  have d : Paid F z (fun i => cache (m i) (b i)) T := p.seq
    ((Fast.paid_ready (fun i => profile (m i) (b i))).mono (fun i => (f i).tape h))
  have u := Fast.Frozen.build_towers (fun i => Fast.parts (hand (m i) (b i)))
    (fun i => (g i).good)
  have towers := (d.paced Q).seq ((u.cap l).mono (fun i => (Fast.time_le
    (profile (m i) (b i))).trans ((Runs.Short.tape_room _ _).2.1.trans ((f i).tape h))))
  have v := d.seq (Fast.paid_headers _ w (fun i =>
    (le_add_of_nonneg_right zero_le_one).trans ((f i).visit h)))
  simp only [cache,Fast.ready,fun i => (g i).good.heads_eq,fun i => (g i).good.fees_eq] at v
  have t := y.thenFixed fix_boardTail w
  have a := t.fst.pair (v.fst.pair (t.snd.pair y.snd.snd))
  have core := ((a.pair v.snd).pair y.snd.fst.snd.snd).paced Q
  have j := (y.fst.fst.fst.snd.fst.pair y.snd.fst).paced Q
  have r := Paid.input (F:=F) (a:=z) (T:=T)
  exact ((core.pair towers).pair j).pair
    ((d.pair (r.fst.snd.fst.fst.fst.pair y.snd.fst.fst)).paced Q)

/-! Specify the executable observer on reduced inputs, retaining a reference to its exact logical state. -/
abbrev Kept (F : Type) := Mem Bool × Thin F × Slim.Start F
abbrev leave (solver : Sparse.Input F → Sparse.Stage F) (z : Data F) :=
  (task z.1 z.2).done solver
def stand (solver : Sparse.Input F → Sparse.Stage F) (z : Data F) :=
  station (frame z.1 z.2) (leave solver z)
def snapshot (solver : Sparse.Input F → Sparse.Stage F) (z : Data F) : Kept F :=
  ((routine solver z).1,thin (routine solver z).2,stand solver z)

def lag (z : Data F) := logFactor (Observed.allot (width z.2))
structure Rate (solver : Sparse.Input F → Sparse.Stage F) (z : Data F) (E : ℕ) (t : ℝ) : Prop where
  pre : Pre z (1/12) t
  batch : (task z.1 z.2).charge E ≤ t
  post : PostFee (frame z.1 z.2) (leave solver z) (1/12) t
  height : (Rescan.height z.2:ℝ) ≤ t

theorem sense (issuer : Issuer F) (g : Forest.Solves solver)
    (e : needed (exactSurvey F) z) :
    Raise.Allowed (task z.1 z.2) ∧ PostOK (frame z.1 z.2) (leave solver z) ∧
    logFactor (leave solver z).2.2.1.1 ≤ lag z ∧
    height (routine solver z).2 ≤ height z.2 ∧ Slim.Fits (stand solver z) := by
  obtain ⟨⟨_,_,_,_,_,q⟩,v⟩ := e
  have p := posted issuer g q v
  refine ⟨permitted q v,p.sound,logFactor_mono (p.pages.trans ?_),p.rows,fit_after issuer g q v⟩
  have l : height z.2 ≤ width z.2 := by
    obtain ⟨m,_,_,_,h,t,_⟩ := q.full.shared
    exact (in_rows t).trans_eq h.filed.length.symm
  unfold Observed.allot
  omega

/-! Connect the sparse archive reader, the priced local jobs and the new global tower directory. -/
theorem paced_result (v : Wide.Service issuer δ (Wide.price δ E) logFactor)
    (d : 0 < δ) (u : δ ≤ 1/2) (g : Forest.Solves solver)
    (e : ∀ i, needed (exactSurvey F) (x i))
    (r : ∀ i, Rate solver (x i) E (T i)) :
    Paced F (fun i => flatten (x i))
      (fun i => (thin (routine solver (x i)).2,stand solver (x i))) T (fun i => lag (x i)) := by
  have p : (0:ℝ) < 1/12 := by norm_num
  have b : Budget T := fun i => (r i).pre.archive.min
  let a := fun i => flatten (x i)
  let Q := fun i => lag (x i)
  have t := fun i => sense issuer g (e i)
  have j := (paid_task p e (fun i => (r i).pre)).paced Q
  have w := j.seq ((Raise.paced (a:=fun i => task (x i).1 (x i).2)
    (fun i => (t i).1) v d u g).mono (fun i => (r i).batch))
  have l := ((fixed_bare.seq fixed_frame).paid a b).paced Q
  have z := (l.pair w).seq (paced_station (m:=fun i => frame (x i).1 (x i).2)
    (b:=fun i => leave solver (x i)) p (fun i => (t i).2.1)
    (fun i => (r i).post) (fun i => (t i).2.2.1))
  have k := Paced.input (F:=F) (a:=a) (T:=T) (Q:=Q)
  exact (k.snd.fst.pair z.fst).pair z.snd

/-! Pay for the new visibility mask against the reconstructed row prefix in the same execution. -/
theorem paced (v : Wide.Service issuer δ (Wide.price δ E) logFactor)
    (d : 0 < δ) (u : δ ≤ 1/2) (g : Forest.Solves solver)
    (e : ∀ i, needed (exactSurvey F) (x i))
    (r : ∀ i, Rate solver (x i) E (T i)) :
    Paced F (fun i => flatten (x i)) (fun i => snapshot solver (x i)) T
      (fun i => lag (x i)) := by
  have b : Budget T := fun i => (r i).pre.archive.min
  let a := fun i => flatten (x i)
  let Q := fun i => lag (x i)
  have w := paced_result v d u g e r
  have t := (Paced.input (F:=F) (a:=a) (T:=T) (Q:=Q)).fst.pair w.fst
  let y := fun i => bare ((x i).1,thin (routine solver (x i)).2)
  have h (i) : (height (y i).2:ℝ) ≤ T i :=
    (Nat.cast_le.mpr (sense issuer g (e i)).2.2.2.1).trans (r i).height
  exact ((t.thenFixed fixed_bare b).thenPaid
    (pay_mask (x:=y) b h (fun i => (r i).pre.pairs))).pair w

/-! Combine actual archive dimensions, local solver costs and final book cost into one per-call allowance. -/
def before (y : Sheet F) :=
  max (max ((pressWidth y:ℝ)+1) (pressTime (1/12) y))
    (max (tapeCost y) (y.2.1.1.1:ℝ))

def after (y : Sheet F) (o : Raise.Done F) :=
  max (linear (receive y o).1)
    (reconstruction (9/4+1/12) (profile y o).1.1 (profile y o).2.1)

def price (E : ℕ) (solver : Sparse.Input F → Sparse.Stage F) (z : Data F) :=
  let a := frame z.1 z.2
  max (max (before a) ((task z.1 z.2).charge E))
    (max (max (after a (leave solver z)) (height z.2:ℝ)) (Slim.bookCost (stand solver z).1))

theorem rate (solver : Sparse.Input F → Sparse.Stage F) (z : Data F) (E : ℕ) :
    Rate solver z E (price E solver z) := by
  unfold price before after
  refine ⟨⟨⟨?_,?_,?_⟩,?_⟩,?_,⟨?_,?_⟩,?_⟩
  · exact le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_left _ _)))
  · exact le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _)))
  · exact le_max_of_le_left (le_max_of_le_left (le_max_of_le_right (le_max_left _ _)))
  · exact le_max_of_le_left (le_max_of_le_left (le_max_of_le_right (le_max_right _ _)))
  · exact le_max_of_le_left (le_max_right _ _)
  · exact le_max_of_le_right (le_max_of_le_left (le_max_of_le_left (le_max_left _ _)))
  · exact le_max_of_le_right (le_max_of_le_left (le_max_of_le_left (le_max_right _ _)))
  · exact le_max_of_le_right (le_max_of_le_left (le_max_right _ _))

/-! Bound physical pile depth by the number of new records after an exchange or repricing. -/
section
open Phys.Reader
variable {M : ℕ}

def DepthFit (s : State F) (N : ℕ) :=
  logFactor (Phys.Roll.depth (unroll s.2.1.1)) ≤ 8*logFactor N

theorem depth_size (x : Refill.File F) (i k : ℕ) : Fast.depth x i k ≤ k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    by_cases h : (x.flags k).2.2.2.2 i = true
    · rw [Fast.depth_add h];exact Nat.succ_le_succ ih
    rw [Fast.depth_skip h];exact ih.trans (Nat.le_succ _)

theorem short_conversion (x : Package F) : Restart.Short (convert x).1 x.1.count := by
  intro i h
  have b : i < x.1.width := h
  change (x.1.towers i).2.1 ≤ _
  rw [Refill.File.towers,tab_in _ _ b,Refill.File.line,tab_in _ _ b]
  exact depth_size _ _ _

theorem depth_convert {x : Package F} (e : s.2.1.1 = (convert x).1)
    (w : width s ≤ N) (l : x.1.count ≤ N) : DepthFit s N := by
  change s.2.1.1.1.1.1.1.1 ≤ N at w
  unfold DepthFit
  rw [e] at w ⊢
  have u := (Rounds.depth_total (short_conversion x)).trans (Nat.mul_le_mul w l)
  exact (logFactor_mono u).trans (Observed.log_bound (by nlinarith [Nat.zero_le (N^3),Nat.zero_le (N^4)]))

theorem depth_next (q : Open a A w L s) (v : Decoder k δ d) (r : Rescan.Room a s N) :
    DepthFit (update d a s) N := by
  have p := (q.next v).2.2
  have b := r.span
  have t := (resumed_count (book d a s)).trans (q.full.tenfold q.ordered)
  apply depth_convert (x:=rejoin (along (book d a s))) rfl
  · omega
  exact t.trans (by change 10*width s ≤ N;omega)

end

end NR53.Branched.Rescan.Renew.Feed
