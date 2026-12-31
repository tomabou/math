import NR53.WideLabReconstruct
import NR53.UncutExtraCost
import NR53.RazorbillIndex
import NR53.FlowSpacePrice

/-! Each full numerical execution supplies the initial stack invariant and a strictly positive interval before each stop. Its sparse transcript suffices for publication. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys.Uncut.Timeline.Track.Wide
open Finset Front Front.Archive
open Front.Archive.Wide
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ} {Q : I → ℕ}
variable {J : Issuer F} {a : Track F} {z : I → X} {d : Seed F}
  {A : Mem (Event F)} {info : Mem (ℕ × ℕ)}

section

abbrev RunData (F : Type) := Mem (Event F) × Mem (ℕ × ℕ)

def record (a : Track F) (d : Seed F) (r : RunData F) : Front.Archive.Wide.Record F :=
  (request r.1 a.start a.wide a.stops r.2,d)

def checked (a : Track F) (r : RunData F) := Realized r.1 a.start a.wide a.stops r.2

theorem timed (h : Full J a) : Timed a.start a.stops :=
  Track.positive_steps h.script

theorem safe (h : Full J a) {r : RunData F} (v : checked a r)
    (c : Clean a.wide (thin a.start).2) :
    Safe (issueReceipt (request r.1 a.start a.wide a.stops r.2)) (fun _ => true)
      (thin (conclude a.start)).2 := by
  have q := Realized.safe_positive v h.base (timed h) c (Extra.not_empty h)
  rw [h.complete] at q
  exact q

def front (a : Track F) := (a.unload,(thin (conclude a.start)).1)

def tail (a : Track F) (r : RunData F) := (a.stops,r)

def signal (a : Track F) (r : RunData F) := ((a.media,(thin (conclude a.start)).1),tail a r)

variable {S : I → Track F} {D : I → Seed F} {R : I → RunData F}

theorem rebuild_stacks (h : ∀ i, Full J (S i)) (v : ∀ i, checked (S i) (R i))
    (c : ∀ i, Clean (S i).wide (thin (S i).start).2)
    (o : ∀ i, Old (D i) (S i).wide (thin (S i).start).2)
    (p : Paced F z (fun i => ((S i).launch,D i)) T Q)
    (b : Paced F z (fun i => tail (S i) (R i)) T Q)
    (t : ∀ i, Front.Archive.Wide.charge (record (S i) (D i) (R i)) ≤ T i)
    (l : ∀ i, logFactor (Front.Archive.Wide.space (record (S i) (D i) (R i))) ≤ Q i) :
    Paced F z (fun i => (thin (conclude (S i).start)).2) T Q := by
  have r : Paced F z (fun i => record (S i) (D i) (R i)) T Q :=
    ((p.fst.fst.snd.fst.pair b.fst).pair
      (b.snd.fst.pair (p.fst.snd.fst.snd.pair b.snd.snd))).pair p.snd
  exact r.seq (((reconstruct _ _ (fun i => safe (h i) (v i) (c i)) o).mono t).cap l)

end

/-! Materialize the last grid from its frame. Trials use only the price packet and auxiliary rows. A commit additionally reconstitutes the whole projected cabinet from the transcript. -/
section
variable {S : I → Track F} {D : I → Seed F} {R : I → RunData F}
  {L : I → ℕ} {δ : ℝ}

theorem material (h : ∀ i, Full J (S i)) (u : 0 < δ)
    (v : Paced F z (fun i => signal (S i) (R i)) T Q)
    (t : ∀ i, (S i).drain δ ≤ T i) :
    Paced F z (fun i => front (S i)) T Q :=
  (v.fst.fst.thenPaid ((Track.materialize u (fun i => (h i).toSound)).mono t)).pair
    v.fst.snd

theorem report (h : ∀ i, Full J (S i)) (u : 0 < δ)
    (v : ∀ i, checked (S i) (R i))
    (c : ∀ i, Clean (S i).wide (thin (S i).start).2)
    (o : ∀ i, Old (D i) (S i).wide (thin (S i).start).2)
    (p : Paced F z (fun i => ((S i).launch,D i)) T Q)
    (b : Paced F z (fun i => signal (S i) (R i)) T Q)
    (g : ∀ i, (S i).drain δ ≤ T i)
    (t : ∀ i, Front.Archive.Wide.charge (record (S i) (D i) (R i)) ≤ T i)
    (l : ∀ i, logFactor (Front.Archive.Wide.space (record (S i) (D i) (R i))) ≤ Q i) :
    Paced F z (fun i => (S i).reportAtEnd) T Q := by
  have y := material h u b g
  have e := rebuild_stacks h v c o p b.snd t l
  exact (y.snd.pair e).pair y.fst

theorem trial_read (h : ∀ i, Full J (S i)) (u : 0 < δ)
    (q : ∀ i, Extra.Auxiliary (S i).wide (conclude (S i).start) (S i).unload)
    (p : Paced F z (fun i => ((S i).launch,(S i).start.1.2.1,L i)) T Q)
    (v : Paced F z (fun i => signal (S i) (R i)) T Q)
    (g : ∀ i, (S i).drain δ ≤ T i)
    (l : ∀ i, Extra.Fits (S i).wide (S i).top (S i).start.1.2.1 (T i)) :
    Paced F z (fun i => verdict (S i).start (L i)) T Q := by
  have y := material h u v g
  have z := p.fst.snd.fst
  have w := (y.snd.pair z.snd).pair y.fst
  have m := ((p.fst.fst.snd.fst.pair z.fst.fst.fst.fst.fst.snd).pair p.snd).pair w
  exact (m.thenPaid (Extra.paid_read l)).congr (fun i => Extra.readout_eq (h i) (q i) (L i))

/-! The numerical routine has a uniform input and output. The ambient width is a bound in the proof and is absent from the executable input. -/
section
open Cruise.Streaming (Ready)
variable {U : ℕ} {B : I → ℕ} {time : ℕ → ℕ → ℝ} {delay : ℕ → ℕ}

structure Bounded (a : Track F) (J : Issuer F) (d : Seed F) (U : ℕ) : Prop extends
    Ready a J U where
  init : Primitive d a.wide (thin a.start).2
  fits : Front.Archive.Wide.capacity d ≤ 10000*U*a.high

abbrev Instance (J : Issuer F) :=
  {x : Track F × Seed F × ℕ // Bounded x.1 J x.2.1 x.2.2}

def entry (i : Instance J) := (i.val.1.launch,i.val.2.1)

def bill (time : ℕ → ℕ → ℝ) (i : Instance J) := time i.val.1.high i.val.2.2

structure Service (J : Issuer F) (δ : ℝ) (time : ℕ → ℕ → ℝ) (delay : ℕ → ℕ) where
  data : Instance J → RunData F
  correct : ∀ i, checked i.val.1 (data i)
  paid : Paid F (entry (J:=J)) (fun i => signal i.val.1 (data i)) (bill time)
  floor : ∀ m U, 0 < m → m ≤ U → ((m*U:ℕ):ℝ) ≤ time m U
  limit : ∃ C : ℕ, ∀ i, i.val.1.drain δ +
    Front.Archive.Wide.charge (record i.val.1 i.val.2.1 (data i)) ≤ C*bill time i
  latency : ∃ C : ℕ, ∀ i,
    logFactor (Front.Archive.Wide.space (record i.val.1 i.val.2.1 (data i))) ≤
      C*delay i.val.2.2

theorem Bounded.positive (h : Bounded a J d U) : 0 < a.high := by
  have := h.selected.fit.rows
  omega

theorem Bounded.height (h : Bounded a J d U) : a.high ≤ U := h.selected.fit.fit.trans h.cols

theorem Bounded.width (h : Bounded a J d U) : a.wide+1 ≤ U :=
  h.selected.fit.cols.trans h.cols

theorem Service.budget (s : Service J δ time delay) (h : Bounded a J d U) :
    1 ≤ time a.high U := by
  have v := h.positive
  exact (Nat.one_le_cast.mpr (Nat.mul_pos v (v.trans_le h.height))).trans
    (s.floor a.high U v h.height)

theorem Service.area (s : Service J δ time delay) (h : Bounded a J d U)
    (p : Extra.Space a.start a.high) :
    Extra.Fits a.wide a.top a.start.1.2.1 (time a.high U) :=
  ⟨(Nat.cast_le.mpr (Nat.mul_le_mul p h.width)).trans (s.floor _ _ h.positive h.height)⟩

theorem scale_delay {Y : Type} {w : I → Y} {P : I → ℕ} (v : Paced F z w T Q)
    (k : ℕ) (u : ∀ i, Q i ≤ k * P i) : Paced F z w T P := by
  obtain ⟨p,C,D,g⟩ := v
  refine ⟨p,C,D*k,fun i q K e r => g i q K e ?_⟩
  rw [Nat.mul_assoc] at r
  exact (Nat.mul_le_mul_left D (u i)).trans r

end

end

end NR53.Phys.Uncut.Timeline.Track.Wide
