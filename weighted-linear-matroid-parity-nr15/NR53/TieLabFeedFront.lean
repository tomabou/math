import NR53.TieLabFeedRefold
import NR53.PrefixRounds
import NR53.FleetHeight
import NR53.SparsePressFlight
import NR53.ReaderRunReask
import NR53.StreamRateBuild

/-! Validity of the complete returned search tableau with cumulative pile sums and a linear ticket bound. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Renew.Feed
section
open Finset Matrix Skew Skew.Hubs Wedge Front
variable {F : Type} [Field F] {r p h n : ℕ} {A : Mat F r p} {J K : Selection p}
  {S T : Selection r} {w : Fin p → ℤ} {L L' : Prices r h}
  {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {f : Fin n → Prop} {m : Fin n → Fin n}
  {d : Mem ℕ} {g : ↥S → Fin n} {i j : ↥S} {M : ℕ}
variable [DecidableEq F] {z : Depot F} {live : Mem Bool}
open Phys
variable {τ : Reprice.Task (Ordinary.Name p S) n}
  {C : Matrix (Fin n) (Fin n) F} {s : Fin n → ℤ}
open scoped symmDiff
variable {V Y : Selection p} {Z : Selection r} {x : Fin n}
variable {a : Layout p S n} {π : Fin n → ℤ}
open Ordinary
variable {v : Addr} {l u : Answer} {o : Switch}
open Phase
variable {d : ℕ} {side : Fin n → Bool}
variable {x : Tableau F} {α : Spin.Structure (Fin n)} {q : Fin n → ℤ}
  {B : Matrix (Fin n) (Fin n) F}
open Reader
local notation "rc" => (Sum.inl : Fin p → Name p S)
variable {m₀ : Bool} {t : Replace.Packet F} {y : Revision F}
  {P₀ : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {H₀ : Form F (Fin n → F)}
open scoped Classical
open Wedge.Spin.ByOwner
open Nested.Seats
open Repair.Actual Repair.Actual.Forest
variable {lit : Mem Bool} {key : ℕ} {d₀ : Packing.IndexStack F}
open Restart Refill Postorder Postorder.Split
variable {old next : Mem Bool} {cap : ℕ} {Y₀ : Sheet F}
open Substitute.Pool
variable {c : Fin p → ℤ} {B₀ : Raise.Batch F}
open Contacts.Remap Phys.Uncut Phys.Uncut.Timeline.Track
variable {issuer : Issuer F} {solver : Sparse.Input F → Sparse.Stage F}
  {out : Raise.Done F}

theorem Posted.complete (u : Posted A w L J S l Y₀ out n d) (c : Y₀.2.1.1.1 = p) :
    Branched.Full A w L J S l (result Y₀ out).1 (result Y₀ out).2 ∧
      anchored (result Y₀ out).1.1 ∧ Rounds.Summed (result Y₀ out).1.1 ∧
      tickets (result Y₀ out).1.1 ≤ 10*n := by
  unfold result
  rw [c]
  have b := u.valid.attach_full u.rank.priority
  have s := Rounds.summed_after (repaired Y₀ out)
  have t : runsReady (convert (repaired Y₀ out)).1 := b.reader_ready s
  exact ⟨b,u.valid.attach_bands u.rank.priority,s,(tickets_le _).trans
    ((Collect.Rapid.Good.count t).trans_le ((count_refresh _).trans u.count))⟩

end

/-! Deterministically run the reprice batch and rebuild one state without changing the owner-independent dual. -/
section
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

def frame (a : Settings) (s : State F) :=
  sheet a.1.1 a.1.2 s.2.1.1 s.2.1.2.2 s.1 s.1 s.2.1.2.1

def task (a : Settings) (s : State F) :=
  supply (frame a s) a.2.2.1 (fresh a s) (a.2.1.1^4+2)

def returned (solver : Sparse.Input F → Sparse.Stage F) (a : Settings) (s : State F) :
    State F :=
  (s.1,result (frame a s) ((task a s).done solver))

def routine (solver : Sparse.Input F → Sparse.Stage F) : Repricer F :=
  fun z =>
    let y := returned solver z.1 z.2
    (mask z.1 y,y)

def renewed (a : Settings) (s : State F) : Settings := (a.1,a.2.1,fresh a s,a.2.2.2)

theorem adjusted (v : observeNow a s = true) :
    chosen a.1.2 (fresh a s) = align (selected a s) (marked a) (visible a) := by
  rw [fresh,ite_eq_left v,paint_correct]

theorem occupied (q : InView (exactSurvey F) a s N A w L) (v : observeNow a s = true) :
    NeZero (width s) := by
  have t : radius a ≤ errorCount a s := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp v).2
  have y : 0 < radius a := pow_pos q.positive _
  have j : errorCount a s ≤ 2*a.1.2 :=
    distance_bound (selected a s ∩ visible a) (marked a ∩ visible a)
  let i : Fin a.1.2 := ⟨0,by omega⟩
  obtain ⟨m,τ,_,_,h,_⟩ := q.full.shared
  have h' : width s = m := h.filed.length
  exact ⟨h'.trans_ne ((Nat.zero_le _).trans_lt ((layout τ).leg (i,false)).isLt).ne'⟩

/-! The observed threshold supplies both a nonempty axis and all prerequisites of the numerical task. -/
theorem submitted (q : InView (exactSurvey F) a s N A (markedCost c (marked a)) L)
    (v : observeNow a s = true) :
    ∃ book : Layout a.1.2 (live a s) (width s),
      Entered (frame a s) (task a s) book A c L (selected a s) (visible a) s.1 := by
  let : NeZero s.2.1.1.1.1.1.1.1 := occupied q v
  have u : Masks s.1 (selected a s) (live a s) :=
    ⟨fun _ => chosen_iff.symm,fun _ => chosen_iff.symm⟩
  exact enter q.full q.ordered u q.valid.basis (adjusted v) (row_window q)

theorem posted (issuer : Issuer F) (g : Forest.Solves solver)
    (q : InView (exactSurvey F) a s N A (markedCost c (marked a)) L)
    (v : observeNow a s = true) :
    Posted A (markedCost c (chosen a.1.2 (fresh a s))) L (selected a s) (live a s) s.1
      (frame a s) ((task a s).done solver) (width s) (height s) := by
  let : NeZero (width s) := occupied q v
  obtain ⟨_,b⟩ := submitted q v
  exact b.post issuer g

theorem permitted (q : InView (exactSurvey F) a s N A (markedCost c (marked a)) L)
    (v : observeNow a s = true) : Raise.Allowed (task a s) := by
  let : NeZero (width s) := occupied q v
  obtain ⟨_,b⟩ := submitted q v
  obtain ⟨_,_,t,_⟩ := b.marked
  exact t.allowed

/-! Observe exactly the saved IDs, raise the prices, and begin a new small-owner window. -/
theorem bounded (issuer : Issuer F) (g : Forest.Solves solver)
    (q : InView (exactSurvey F) a s N A (markedCost c (marked a)) L)
    (v : observeNow a s = true) :
    let y := returned solver a s
    Current (renewed a s) A (markedCost c (chosen a.1.2 (fresh a s))) L y ∧
      Room (renewed a s) y N ∧ Light y N := by
  have o := posted issuer g q v
  obtain ⟨b,e,t,r⟩ := o.complete rfl
  have p : height (returned solver a s) ≤ height s := o.rows
  have m : width (returned solver a s) ≤ width s := o.size
  have h : Observe (selected a s) (marked a) (chosen a.1.2 (fresh a s)) := by
    rw [adjusted v]
    exact observe_align ..
  refine ⟨⟨q.valid.observe h,b,e,t,(Nat.mul_le_mul_left 5 p).trans q.rows,q.entry⟩,?_,?_⟩
  · obtain ⟨g,w,u,x,y⟩ := q.room
    unfold renewed
    constructor <;> (try dsimp only) <;> omega
  apply r.trans
  have j := q.room.span
  exact (by omega : 10*width s ≤ 152*N).trans (Nat.le_mul_of_pos_right _ (logFactor_pos N))

theorem repriced (issuer : Issuer F) (g : Forest.Solves solver) :
    Repriced (exactSurvey F) (routine solver) := by
  constructor
  intro a s N h A c L q v
  obtain ⟨y,m,l⟩ := bounded issuer g q v
  exact ⟨rfl,at_entry y m l⟩

/-! The observation procedure reads only the surface and the current basis bits, even on a delayed input. -/
section
open Restart Refill Postorder.Split Contacts.Remap Restitch
variable {T : I → ℝ} {Q : I → ℕ} {m : I → Sheet F} {b : I → Raise.Done F}
  {x : I → Data F} {Y : Sheet F} {out : Raise.Done F}

abbrev Thin (F : Type) := Answer × Surface F
abbrev Plain (F : Type) := Settings × Thin F

def thin (s : State F) : Thin F := (s.1,s.2.1)
def flatten (z : Data F) : Plain F := (z.1,thin z.2)
def bare (x : Plain F) : Data F := (x.1,x.2.1,x.2.2,clearIndex F)

theorem fixed_bare : Fixed F (@bare F _) := by
  have t := Fixed.var (F:=F) (X:=Plain F)
  exact t.fst.pair (t.snd.fst.pair (t.snd.snd.pair fixed_clear))

theorem fixed_frame : Fixed F (fun z : Data F => frame z.1 z.2) := by
  have t := Fixed.var (F:=F) (X:=Data F)
  have b := t.snd.snd.fst
  have sizes := t.fst.fst.snd.pair (t.fst.fst.fst.pair b.fst.fst.fst.fst.fst.fst)
  exact b.fst.pair ((sizes.pair (b.snd.snd.pair (t.snd.fst.pair t.snd.fst))).pair b.snd.fst)

/-! Open and normalize the current physical archive by the sparse reader. -/
def pressWidth (y : Sheet F) := (job y).width
def tapeCost (y : Sheet F) :=
  Runs.Short.tapeTime (Observed.layout (pressWidth y) (press y).2) (clips y)

structure PreFee (y : Sheet F) (δ T : ℝ) : Prop where
  width : (pressWidth y:ℝ)+1 ≤ T
  press : pressTime δ y ≤ T
  tape : tapeCost y ≤ T

theorem PreFee.min {t : ℝ} (h : PreFee Y δ t) : 1 ≤ t :=
  (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans h.width

theorem fixed_pressWidth : Fixed F (@pressWidth F _) := by
  have t := Fixed.var (F:=F) (X:=Sheet F)
  exact t.snd.fst.fst.snd.snd

theorem paid_press_pack (h : 0 < δ) (g : ∀ i, Backed (m i))
    (l : ∀ i, runsReady (m i).1) (r : ∀ i, PreFee (m i) δ (T i)) :
    Paid F m (fun i => (press (m i),clips (m i),exceptions (m i))) T := by
  have y := (paid_sparse h m g l).mono (fun i => (r i).press)
  exact y.fst.pair (y.snd.pair ((paid_directory h m g l).mono (fun i => (r i).press)))

/-! Tabulate sparse interval starts and exceptional entries on the unchanged coordinate grid. -/
theorem paid_press_map (h : 0 < δ) (g : ∀ i, Backed (m i))
    (l : ∀ i, runsReady (m i).1) (r : ∀ i, PreFee (m i) δ (T i)) :
    Paid F m (fun i => (press (m i),Forest.spansOf (m i).2.2.1.2.1 (job (m i)))) T := by
  have p := paid_press_pack h g l r
  have w : Budget T := fun i => (r i).min
  have u := (fixed_pressWidth.paid m w).pair p.fst.snd
  have v := u.seq (Observed.paid_layout w
    (fun i => (le_add_of_nonneg_right zero_le_one).trans (r i).width)
    (fun i => (press (m i)).2))
  exact p.fst.pair ((v.pair p.snd).seq ((Fast.paid_spans _).mono (fun i => (r i).tape)))

end

end

end NR53.Branched.Rescan.Renew.Feed
