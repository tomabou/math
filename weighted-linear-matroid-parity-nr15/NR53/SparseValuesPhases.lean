import NR53.SparseStageIssue
import NR53.SparseDeskWitness
import NR53.UncutSegments
import NR53.DeltaTablesShift

/-! Execute the three loops in the prescribed order with one shared charge. All slot arithmetic is local. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Phys.Uncut.Timeline.Track
open Finset

section
variable {L : Finset ℕ} {s r t j i k : ℕ}
variable {F : Type} [Field F] [DecidableEq F] {a : Track F} {δ : ℝ}
  {I : Type*} {A : I → Track F} {S R : I → ℕ} {V : I → Finset ℕ} {J : Issuer F}
open Held.Online Held.Online.Sweep Held.Online.Flex
open SparseKeys
variable {x : Packet} {X : I → Packet} {Q : I → Tape F}
open Alarm.Pilot (fetch message)
open Windows.Pending (span)
variable {Y : Type} {y : I → Y} {T : I → ℝ} {m n w : ℕ} {o b : Bool}
variable {N M D : I → ℕ} {P U : I → Mem ℕ} {E : I → Series} {p u : Mem ℕ} {e : Series}
open Held.Online.Flex.Mass
variable {f : Held.Offset F} {g : Mem Bool} {B : I → Held.Offset F} {G : I → Mem Bool}
  {l : Series} {H : I → Series}

section
variable {Z : Type} {z : I → Z} {d : Y → Held.Offset F}

theorem paid_pass (r : 0 < δ) (v : ∀ i, (A i).Sound)
    (f : Fixed F (fun x : Y × ℕ => d x.1 x.2))
    (h : ∀ i, Passage (A i) (S i) (N i) (M i) (D i) o (P i) (U i) (d (y i)) (E i) (H i))
    (b : ∀ i, (A i).sliceRate δ (S i) (N i) (M i) ((E i).1+(H i).1) ≤ T i)
    (c : Issued F z N M D P U E H y T)
    (w : Paid F z (fun i => (A i).window) T)
    (g : Paid F z (fun i => (A i).desk (S i)) T) :
    Paid F z (fun i => (A i).desk (S i+(M i+3*N i))) T := by
  have t : Budget T := fun i => slice_one.trans (b i)
  have k (i) := (h i).rates (δ:=δ)
  have a := paid_transfer r v (fun i => (h i).first) (fun i => (k i).1.trans (b i))
    (c.line t true o) w
  have e := paid_transfer r v (fun i => (h i).second) (fun i => (k i).2.1.trans (b i))
    (c.line t false o) w
  have m := paid_shears r v f (fun i => (h i).updates) (fun i => (k i).2.2.trans (b i))
    c.shear c.snd.fst.fst.snd w
  cases o
  · exact (e (a (m g))).congr (fun i => congrArg (A i).desk
      (by simp only [classSlot,ite_false,Bool.false_eq_true];omega))
  have j := (e (a g)).congr (f:=fun i => (A i).desk (moveSlot (S i) (N i) true))
    (fun i => congrArg (A i).desk (Nat.add_assoc _ _ _))
  exact (m j).congr (fun i => congrArg (A i).desk
    (by simp only [moveSlot,ite_true];omega))

end

/-! Connect the two successive class refinements with the physical states used by the recorded execution. -/
section
open Skew Skew.Hubs Front Front.Look Bands Alarm
variable {π : Relay.Scan F} {c : ℕ} {γ : Device F}

def dockAt (a : Track F) (π : Relay.Scan F) (γ : Device F) (i : ℕ) :=
  (a.frontArg π γ i).2

def resumeAt (a : Track F) (π : Relay.Scan F) (γ : Device F) (i : ℕ) :=
  (a.backArg π γ i).1.2

def stageLabels (a : Track F) (π : Relay.Scan F) (γ : Device F) (i : ℕ) :=
  labels (a.dockAt π γ i)

def stateLabels (a : Track F) (i : ℕ) := owners (a.states i)

theorem ordered_at_stop (v : a.Sound) (h : i ≤ a.stops) :
    Ordered a.wide (a.states i) := by
  induction i with
  | zero => exact v.order
  | succ i ih =>
    obtain ⟨U,H,r,D,R,W,⟨w⟩⟩ := Cruise.covers v (j:=i) h
    rw [state_next]
    exact (ih (by omega)).hop w

theorem stop_dims (v : Recorded J a) (r : Relay.Performs π c) (h : i < a.stops) :
    localRows (a.dockAt π γ i) = a.top+1 ∧ localCols (a.dockAt π γ i) = a.wide+1 := by
  have z : (a.states i).1.1.1.1.1.2 = a.top := congrArg Prod.snd (dims _ _)
  have d := local_eq (reconstructed (g₃:=γ) v r h.le) (a.frame i)
  rw [z] at d
  exact d

theorem stop_crossings (v : Recorded J a) (r : Relay.Performs π c) (h : i < a.stops)
    (γ : Device F) :
    Crossing (a.wide+1) (a.top+1) (a.stateLabels i) (a.stageLabels π γ i) ∧
    Crossing (a.wide+1) (a.top+1) (a.stateLabels (i+1)) (a.stageLabels π γ i) := by
  have z : (a.states i).1.1.1.1.1.2 = a.top := congrArg Prod.snd (dims _ _)
  obtain ⟨U,H,o,D,R,W,⟨w⟩⟩ := Cruise.covers v.toSound h
  have b := ordered_at_stop v.toSound h.le
  have l := reconstructed (g₃:=γ) v r h.le
  have x := crossing_before w l (a.frame i) b
  have y := crossing_after w l (a.frame i) b
  rw [z] at x y
  unfold stateLabels
  rw [state_next]
  exact ⟨x,y⟩

end

end

/-! The reference issuer and the sparse implementation use the same commands on every relevant input address, before and after the report. -/
section
variable {L : Finset ℕ} {s t j i k : ℕ}
variable {F : Type} [Field F] [DecidableEq F] {a : Track F} {δ : ℝ}
  {I : Type*} {A : I → Track F} {S R : I → ℕ} {V : I → Finset ℕ} {J : Issuer F}
open Held.Online Held.Online.Sweep Held.Online.Flex
open SparseKeys
variable {x : Packet} {X : I → Packet} {Q : I → Tape F}
open Alarm.Pilot (fetch message)
open Windows.Pending (span)
variable {Y : Type} {y : I → Y} {T : I → ℝ} {m n w : ℕ} {o b : Bool}
variable {N M D : I → ℕ} {P U : I → Mem ℕ} {E : I → Series} {p u : Mem ℕ} {e : Series}
open Held.Online.Flex.Mass
variable {f : Held.Offset F} {g : Mem Bool} {B : I → Held.Offset F} {G : I → Mem Bool}
  {l : Series} {H : I → Series}
open Skew Skew.Hubs Front Front.Look Bands Alarm
variable {π : Relay.Scan F} {c : ℕ} {γ : Device F}

section

def toTape (t n m : ℕ) (p u : Mem ℕ) (f : Held.Offset F) :=
  stitch (sectionTape F t true n m p u) (n+n) (two t m f (readModes n m u))

def fromTape (t n m : ℕ) (p u : Mem ℕ) (f : Held.Offset F) :=
  stitch (two t m f (readModes n m u)) (m+n) (sectionTape F t false n m p u)

variable (v : Recorded J a) (r : Relay.Performs π c) (h : i < a.stops) (γ : Device F)
include v r h

theorem before_tape (z : j < a.length) :
    a.tape (a.pos i+j) = toTape i (a.wide+1) (a.top+1) (a.stateLabels i)
      (a.stageLabels π γ i) (entering (a.dockAt π γ i)) j := by
  have q := front_segment v r h γ j z
  have d : leading (a.dockAt π γ i) = a.length := by
    have u := leading_eq (v₀:=a.frame i) (reconstructed (g₃:=γ) v r h.le)
    rw [show (a.states i).1.1.1.1.1.2 = a.top from congrArg Prod.snd (dims _ _)] at u
    exact u
  change _ = (J.request.run (i,a.dockAt π γ i)).1 j at q
  rw [(J.left _ _).1,densify,d,tab_in _ _ z] at q
  obtain ⟨x,y⟩ := stop_dims (γ:=γ) v r h
  rw [q,requestTape,beforePart,cutSize,inwardSteps,modes,x,y]
  rfl

theorem after_tape (z : j < a.length) :
    a.tape (a.middle i+j) = fromTape i (a.wide+1) (a.top+1) (a.stateLabels (i+1))
      (a.stageLabels π γ i) (leaving (a.resumeAt π γ i)) j := by
  have q := back_segment v r h γ j z
  have d : trailing (a.resumeAt π γ i).1 = a.length := by
    have u := trailing_eq (v₀:=a.frame i) (reconstructed (g₃:=γ) v r h.le)
    rw [show (a.states i).1.1.1.1.1.2 = a.top from congrArg Prod.snd (dims _ _)] at u
    exact u
  change _ = (J.resume.run ((i,a.resumeAt π γ i),owners (hopBack (a.states i)))).1 j at q
  rw [(J.right _ _ _).1,densify,d,tab_in _ _ z] at q
  obtain ⟨x,y⟩ := stop_dims (γ:=γ) v r h
  have g : (a.resumeAt π γ i).1 = a.dockAt π γ i := rfl
  have e : Uncut.stops (a.dockAt π γ i) =
      localRows (a.dockAt π γ i)+localCols (a.dockAt π γ i) := rfl
  rw [q,resumeTape,afterPart,outwardSteps,g,modes,e,x,y,stateLabels,state_next]
  rfl

end

/-! The two support conditions are sufficient for the sparse implementation of the actual recorded half steps. -/
section

def Supports (n : ℕ) (f : Held.Offset F) (l : Series) :=
  Bounded n l ∧ ∀ j < n, (f j).2 ≠ 0 → j ∈ members l

def Arrival (a : Track F) (π : Relay.Scan F) (γ : Device F) (i : ℕ) (e l : Series) :=
  covered (a.wide+1) (a.stateLabels i) (a.stageLabels π γ i) e ∧
    Supports (a.wide+1) (entering (a.dockAt π γ i)) l

def Departure (a : Track F) (π : Relay.Scan F) (γ : Device F) (i : ℕ) (e l : Series) :=
  covered (a.wide+1) (a.stateLabels (i+1)) (a.stageLabels π γ i) e ∧
    Supports (a.wide+1) (leaving (a.resumeAt π γ i)) l

variable (v : Recorded J a) (r : Relay.Performs π c) (h : i < a.stops)
include v r h

theorem arrival_pass (x : Arrival a π γ i e l) :
    Passage a (a.pos i) (a.wide+1) (a.top+1) i true (a.stateLabels i) (a.stageLabels π γ i)
      (entering (a.dockAt π γ i)) e l := by
  refine ⟨Nat.succ_pos _,v.fit.cols,in_front h,(stop_crossings v r h γ).1,
    x.1,x.2.1,x.2.2,?_,?_⟩
  · intro j z
    rw [classSlot,ite_eq_left rfl,before_tape v r h γ (by unfold length half;omega),
      toTape,stitch,ite_eq_left z]
  intro j z
  rw [moveSlot,ite_eq_left rfl,Nat.add_assoc,before_tape v r h γ (by unfold length half;omega),
    toTape,stitch,ite_eq_right (by omega),Nat.add_sub_cancel_left]

theorem departure_pass (x : Departure a π γ i e l) :
    Passage a (a.middle i) (a.wide+1) (a.top+1) i false (a.stateLabels (i+1)) (a.stageLabels π γ i)
      (leaving (a.resumeAt π γ i)) e l := by
  refine ⟨Nat.succ_pos _,v.fit.cols,in_back h,(stop_crossings v r h γ).2,
    x.1,x.2.1,x.2.2,?_,?_⟩
  · intro j z
    rw [classSlot,ite_eq_right Bool.false_ne_true,Nat.add_assoc,
      after_tape v r h γ (by unfold length half;omega),fromTape,stitch,
      ite_eq_right (by omega),Nat.add_sub_cancel_left]
  intro j z
  rw [moveSlot,ite_eq_right Bool.false_ne_true,
    after_tape v r h γ (by unfold length half;omega),fromTape,stitch,ite_eq_left z]

end

end

/-! The public data consist of two ordinary arrays of equal length, one for addresses and one for payloads. A payload is read only by its position in the list. -/
section
variable {L : Finset ℕ} {s r t j i k : ℕ}
variable {F : Type} [Field F] [DecidableEq F] {a : Track F} {δ : ℝ}
  {I : Type*} {A : I → Track F} {S R : I → ℕ} {V : I → Finset ℕ} {J : Issuer F}
open Held.Online Held.Online.Sweep Held.Online.Flex
open SparseKeys
variable {x : Packet} {X : I → Packet} {Q : I → Tape F}
open Alarm.Pilot (fetch message)
open Windows.Pending (span)
variable {Y : Type} {y : I → Y} {T : I → ℝ} {m n w : ℕ} {o b : Bool}
variable {N M D : I → ℕ} {P U : I → Mem ℕ} {E : I → Series} {p u : Mem ℕ} {e : Series}
open Held.Online.Flex.Mass
variable {f : Held.Offset F} {g : Mem Bool} {B : I → Held.Offset F} {G : I → Mem Bool}
  {l : Series} {H : I → Series}
variable {Z : Type} {z : I → Z} {C : Type} {d : C} {b₀ q₀ : Mem C}

def contents (d : C) (e : Series) (q : Mem C) :=
  tab d e.1 (fun j => q (e.2 j))

def copyList (b : Mem C) (e : Series) (a : Mem C) :=
  scan b (fun i v => store v (e.2 i) (a i))

theorem copy_prefix (h : k ≤ e.1) :
    copyList b₀ e (contents d e q₀) k j =
      if j ∈ (Finset.range k).image e.2 then q₀ j else b₀ j := by
  induction k with
  | zero => simp [copyList,scan]
  | succ k ih =>
    change store (copyList b₀ e (contents d e q₀) k) (e.2 k) (contents d e q₀ k) j = _
    rw [range_add_one,image_insert]
    by_cases a : j = e.2 k
    · subst j
      rw [store_same,contents,tab_in _ _ h,ite_eq_left (mem_insert_self ..)]
    simp only [store_other _ _ a,ih (by omega),mem_insert,a,false_or]

theorem copy_owners (h : covered n p u e) :
    copyList p e (contents 0 e u) e.1 = u := by
  funext i
  rw [copy_prefix le_rfl]
  split
  · rfl
  next z => exact by_contra fun l => z (h.2 i l)

theorem paid_copy {b q : I → Mem C} (h : Budget T)
    (l : ∀ i, ((E i).1:ℝ) ≤ T i)
    (a : Paid F z b T) (v : Paid F z E T) (w : Paid F z q T) :
    Paid F z (fun i => copyList (b i) (E i) (q i) (E i).1) T := by
  let K := Mem C × Series × Mem C
  have x := Fixed.var (F:=F) (X:=K)
  have f := Fixed.var (F:=F) (X:=(K × ℕ) × Mem C)
  have g := f.fst.fst.snd
  have r := f.snd.put (g.fst.snd.get f.fst.snd) (g.snd.get f.fst.snd)
  exact (a.pair (v.pair w)).seq (x.snd.fst.fst.payScan x.fst r _ h l)

/-! Starting from the old ledger, construct the entire new ledger from a list of new labels only at listed addresses. -/
theorem paid_revision (h : Budget T) (l : ∀ i, ((E i).1:ℝ) ≤ T i)
    (d : ∀ i, covered (N i) (P i) (U i) (E i)) (m : Paid F z M T)
    (a : Paid F z (fun i => book (N i) (M i) (P i)) T)
    (v : Paid F z E T) (w : Paid F z (fun i => contents 0 (E i) (U i)) T) :
    Paid F z (fun i => book (N i) (M i) (U i)) T := by
  have b : Paid F z U T := (paid_copy h l a.fst v w).congr fun i => copy_owners (d i)
  have y := a.pair (m.pair (v.pair b))
  let K := Ledger × ℕ × Series × Mem ℕ
  have x := Fixed.var (F:=F) (X:=K)
  have g := Fixed.var (F:=F) (X:=K × ℕ)
  have r := paid_patch (T:=T) x.snd.fst x.fst x.snd.snd.fst
    (u₁:=fun t => t.2.2.2) (g.fst.snd.snd.snd.get g.snd)
  exact (y.seq (r _ h l)).congr fun i => patch_exact (d i)

/-! Missing coefficients are zero. The unused partner index of a zero shear has no effect on its command. -/
section

def reducedOffsets (l : Series) (f : Held.Offset F) : Held.Offset F :=
  copyList (fun _ => (0,0)) l (contents (0,0) l f) l.1

omit [DecidableEq F] in
theorem absent_zero (h : j ∉ members l) : reducedOffsets l f j = (0,0) := by
  unfold members at h
  rw [reducedOffsets,copy_prefix le_rfl,ite_eq_right h]

theorem copy_single (h : Supports n f l) (v : j < n) :
    single t b f g j = single t b (reducedOffsets l f) g j := by
  by_cases a : j ∈ members l
  · unfold members at a
    rw [single,single,reducedOffsets,copy_prefix le_rfl,ite_eq_left a]
  have d : (f j).2 = 0 := by_contra fun t => a (h.2 _ v t)
  simp [single,Flex.choose,instr,d,absent_zero a]

theorem Passage.reduced (v : Passage a s n m t o p u f e l) :
    Passage a s n m t o p u (reducedOffsets l f) e l := by
  refine ⟨v.pos,v.width,v.fit,v.cr,v.delta,v.bound,?_,v.cls,?_⟩
  · intro j _ h
    by_contra a
    exact h (by rw [absent_zero a])
  intro j h
  rw [v.mov _ h,two,two,stitch,stitch]
  have y := v.cr.size
  split
  · exact copy_single ⟨v.bound,v.moves⟩ (by omega)
  exact copy_single ⟨v.bound,v.moves⟩ (by omega)

theorem paid_offsets (h : Budget T) (l : ∀ i, ((H i).1:ℝ) ≤ T i)
    (v : Paid F z H T) (w : Paid F z (fun i => contents (0,0) (H i) (B i)) T) :
    Paid F z (fun i => reducedOffsets (H i) (B i)) T :=
  paid_copy h l ((((Fixed.num 0).pair (.lit 0)).empty).paid z h) v w

end

/-! Both directions use one sparse input format. The starting ledger is the fine one on the way in and the coarse one on the way out. -/
abbrev Edits (F : Type) := (Series × Mem ℕ) × Series × Mem (ℕ × F)

def edits (e l : Series) (u : Mem ℕ) (f : Held.Offset F) : Edits F :=
  ((e,contents 0 e u),l,contents (0,0) l f)

theorem paid_ledgers (h : Budget T) (l : ∀ i, ((E i).1:ℝ) ≤ T i)
    (b : ∀ i, covered (N i) (P i) (U i) (E i)) (m : Paid F z M T)
    (p : Paid F z (fun i => book (N i) (M i) (basisOf (P i) (U i) o)) T)
    (a : Paid F z (fun i => edits (E i) (H i) (landing (P i) (U i) o) (B i)) T) :
    Paid F z (fun i => (book (N i) (M i) (P i), book (N i) (M i) (U i))) T := by
  cases o
  · exact (paid_revision h l (fun i => (b i).rev) m p a.fst.fst a.fst.snd).pair p
  exact p.pair (paid_revision h l b m p a.fst.fst a.fst.snd)

theorem paid_landing (o : Bool)
    (p : Paid F z (fun i => (book (N i) (M i) (P i),book (N i) (M i) (U i))) T) :
    Paid F z (fun i => book (N i) (M i) (landing (P i) (U i) o)) T := by
  cases o
  · exact p.fst
  exact p.snd

/-! One concrete program takes the old ledger and desk plus sparse scalar edits and returns both updated objects. No new label or offset array is passed as an input. -/
def startPass (a : Track F) (s n m t : ℕ) (p : Mem ℕ) :=
  (((n,m),t),a.window,book n m p,a.desk s)

def finishPass (a : Track F) (s n m : ℕ) (u : Mem ℕ) :=
  (book n m u,a.desk (s+(m+3*n)))

theorem paid_batch (r : 0 < δ) (v : ∀ i, (A i).Sound)
    (h : ∀ i, Passage (A i) (S i) (N i) (M i) (D i) o (P i) (U i) (B i) (E i) (H i)) :
    Paid F (fun i => ((A i).startPass (S i) (N i) (M i) (D i) (basisOf (P i) (U i) o),
      edits (E i) (H i) (landing (P i) (U i) o) (B i)))
      (fun i => (A i).finishPass (S i) (N i) (M i) (landing (P i) (U i) o))
      (fun i => (A i).sliceRate δ (S i) (N i) (M i) ((E i).1+(H i).1)) := by
  let T := fun i => (A i).sliceRate δ (S i) (N i) (M i) ((E i).1+(H i).1)
  let Y := fun i => ((A i).startPass (S i) (N i) (M i) (D i) (basisOf (P i) (U i) o),
    edits (E i) (H i) (landing (P i) (U i) o) (B i))
  have t : Budget T := fun _ => slice_one
  have l (i) : (↑((E i).1+(H i).1):ℝ) ≤ T i :=
    (le_add_of_nonneg_right zero_le_one).trans list_fee
  have u (i) : ((E i).1:ℝ) ≤ T i := (Nat.cast_le.mpr (Nat.le_add_right ..)).trans (l i)
  have w (i) : ((H i).1:ℝ) ≤ T i := (Nat.cast_le.mpr (Nat.le_add_left ..)).trans (l i)
  have x := Paid.input (F:=F) (a:=Y) (T:=T)
  have q := paid_ledgers t u (fun i => (h i).delta) x.fst.fst.fst.snd x.fst.snd.snd.fst x.snd
  have a := paid_offsets t w x.snd.snd.fst x.snd.snd.snd
  have b := x.fst.fst.pair (((x.snd.fst.fst.pair x.snd.snd.fst).pair q).pair a)
  have f := Fixed.var (F:=F) (X:=Held.Offset F × ℕ)
  exact (paid_landing o q).pair (paid_pass (d:=id) (y:=fun i => reducedOffsets (H i) (B i))
    r v (f.fst.get f.snd) (fun i => (h i).reduced) (T:=T) (fun i => le_rfl)
    b x.fst.snd.fst x.fst.snd.snd.snd)

end

/-! Sparse interfaces at the real request and resume points. The output ledger and board of a phase become the next phase's inputs. -/
section
variable {L : Finset ℕ} {s t j i k : ℕ}
variable {F : Type} [Field F] [DecidableEq F] {a : Track F} {δ : ℝ}
  {I : Type*} {A : I → Track F} {S R : I → ℕ} {V : I → Finset ℕ} {J : Issuer F}
open Held.Online Held.Online.Sweep Held.Online.Flex
open SparseKeys
variable {x : Packet} {X : I → Packet} {Q : I → Tape F}
open Alarm.Pilot (fetch message)
open Windows.Pending (span)
variable {Y : Type} {y : I → Y} {T : I → ℝ} {m n w : ℕ} {o b : Bool}
variable {N M D : I → ℕ} {P U : I → Mem ℕ} {E : I → Series} {p u : Mem ℕ} {e : Series}
open Held.Online.Flex.Mass
variable {f : Held.Offset F} {g : Mem Bool} {B : I → Held.Offset F} {G : I → Mem Bool}
  {l : Series} {H : I → Series}
open Skew Skew.Hubs Front Front.Look Bands Alarm
variable {π : Relay.Scan F} {c : ℕ} {γ : Device F}

def beforeBoard (a : Track F) (i : ℕ) :=
  (book (a.wide+1) (a.top+1) (a.stateLabels i),a.desk (a.pos i))

def midBoard (a : Track F) (π : Relay.Scan F) (γ : Device F) (i : ℕ) :=
  (book (a.wide+1) (a.top+1) (a.stageLabels π γ i),a.desk (a.middle i))

def beforeEdits (a : Track F) (π : Relay.Scan F) (γ : Device F) (i : ℕ) (e l : Series) :=
  edits e l (a.stageLabels π γ i) (entering (a.dockAt π γ i))

def afterEdits (a : Track F) (π : Relay.Scan F) (γ : Device F) (i : ℕ) (e l : Series) :=
  edits e l (a.stateLabels (i+1)) (leaving (a.resumeAt π γ i))

def boardArgs (a : Track F) (i : ℕ) (x : Ledger × Desk F) (d : Edits F) :=
  ((((a.wide+1,a.top+1),i),a.window,x),d)

variable (r : 0 < δ) (v : ∀ i, Recorded J (A i)) (b₀ : Relay.Performs π c)
  (j₁ : ∀ i, S i < (A i).stops)
include r v b₀ j₁

theorem paid_before_board (h : ∀ i, Arrival (A i) π γ (S i) (E i) (H i)) :
    Paid F (fun i => (A i).boardArgs (S i) ((A i).beforeBoard (S i))
      ((A i).beforeEdits π γ (S i) (E i) (H i)))
      (fun i => (A i).midBoard π γ (S i))
      (fun i => (A i).sliceRate δ ((A i).pos (S i)) ((A i).wide+1) ((A i).top+1)
        ((E i).1+(H i).1)) :=
  paid_batch r (fun i => (v i).toSound) (fun i => arrival_pass (v i) b₀ (j₁ i) (h i))

theorem paid_after_board (h : ∀ i, Departure (A i) π γ (S i) (E i) (H i)) :
    Paid F (fun i => (A i).boardArgs (S i) ((A i).midBoard π γ (S i))
      ((A i).afterEdits π γ (S i) (E i) (H i)))
      (fun i => (A i).beforeBoard (S i+1))
      (fun i => (A i).sliceRate δ ((A i).middle (S i)) ((A i).wide+1) ((A i).top+1)
        ((E i).1+(H i).1)) :=
  (paid_batch r (fun i => (v i).toSound)
    (fun i => departure_pass (v i) b₀ (j₁ i) (h i))).congr fun i =>
      Prod.ext rfl (congrArg (A i).desk (mid_next _ _))

end

end NR53.Phys.Uncut.Timeline.Track
