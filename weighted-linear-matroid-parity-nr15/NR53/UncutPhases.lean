import NR53.UncutFlags
import NR53.FlexInvoice

/-! The same proof of the before and after views applies when ordinary pairs keep a two-by-two map across stops. No fresh orientation is needed for a continuing ordinary pair. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys
open Finset Matrix Skew Skew.Hubs Front Wedge Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s r : Fin n → ℤ} {h h' : Fin n → Pile F} {j i k : Fin n} {L G : Set (Fin n)}
  {a b root : Fin n → Fin n} {A B C : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
  {u v : Fin n → Fin n → F} {x y : Fin n → F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}
variable {U H : Type} {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)}
  {o : H → Prop} {t : ℕ}
variable [Fintype U] {E : R.Resolution}
variable [DecidableEq F] {z : Cabinet F} {f : Grid F} {b₀ m : ℕ}
namespace Uncut
open Front.Look
variable {v₀ : Held.Frame F} {b₁ : Pocket F} {w : Look R z P}
  {X : Type} {j₀ : ℕ}
open Held.Online.Sweep
variable {d e : Held.Offset F} {α : Fin n → Fin n} {g₀ : Fin n → F}
  {v₁ : Held.Frame F} {r₀ : Tops F} {t₀ : ℕ}
open Held.Online.Flex
variable {p₀ u₀ : Mem ℕ} {g₁ : Mem Bool}

def inwardSteps (t : ℕ) (a : Control F) :=
  two t (localRows a) (entering a) (modes a)

def outwardSteps (t : ℕ) (a : Back F) :=
  two t (localRows a.1) (leaving a) (modes a.1)

/-! Shifted physical labels retain the mathematical nesting of hubs. The row condition used for full transfers follows from the old forest's binary property. -/
section
open Bands
variable {β : Fin n → Fin n} {slot : Mem ℕ}

theorem Labels.refines (h : Labels α p₀) (v : Labels β u₀) (e : ∀ i, β (α i) = β i) :
    Refines (n+1) p₀ u₀ := by
  rintro (_|i) l
  · rw [h.zero]
  let k : Fin n := ⟨i,Nat.lt_of_succ_lt_succ l⟩
  rw [h.axis k,v.axis,v.axis k,e]

theorem Labels.members (l : Labels α p₀) (i j : Fin n) :
    p₀ (i.val+1) = p₀ (j.val+1) ↔ α i = α j := by rw [l.axis,l.axis];simp [Fin.val_inj]

theorem Labels.binary (l : Labels α p₀) (v : ∀ i, binary (side (small n m)) {j | α j = α i}) :
    Wooded (n+1) (m+1) p₀ := by
  rintro (_|i) h b
  · exact ⟨0,Nat.succ_pos _,rfl⟩
  let k : Fin n := ⟨i,Nat.lt_of_succ_lt_succ h⟩
  by_contra q
  have e (j : Fin n) (a : α j = α k) : side (small n m) j = false := by
    have w : ¬ j.val < m := fun r => q ⟨j.val+1,Nat.succ_lt_succ r,(l.members j k).mpr a⟩
    simp [side,small,w]
  obtain ⟨s,t,d⟩ := v k e
  have w : Held.Online.Flex.group (n+1) p₀ (i+1) ⊆ {s.val+1,t.val+1} := by
    intro j y
    obtain ⟨u,h⟩ := member.mp y
    cases j with
    | zero =>
      rw [l.zero,l.axis k] at h
      omega
    | succ j =>
      let f : Fin n := ⟨j,Nat.lt_of_succ_lt_succ u⟩
      change f.val+1 ∈ _
      rcases d f ((l.members f k).mp h) with h|h <;> simp [h]
  have r := Finset.card_le_card w
  have y : #({s.val+1,t.val+1} : Finset ℕ) ≤ 2 :=
    (card_insert_le _ _).trans_eq (by simp)
  exact b.not_ge (r.trans y)

theorem Labels.wooded (a : InputOK R z.1.1.1.1) (v : Ordered n z)
    (l : Labels (Wedge.home R) p₀) : Wooded (n+1) (z.1.1.1.1.1.2+1) p₀ := by
  apply l.binary
  intro i
  have v' := (((Bands.neat a).mp v) (R.ofAxis i)).thin.small
  have w : {j | Wedge.home R j = Wedge.home R i} = {j | R.ofAxis j = R.ofAxis i} :=
    Set.ext fun _ => home_iff _ _ _
  rw [w]
  exact v'

/-! The two changes of partition in a real stop satisfy the generic transfer conditions using the owner arrays and the old-forest invariant. -/
theorem crossing_before (w : Look R z P) (h : Denotes z n b₁) (v : Held.Frame F)
    (a : Bands.Ordered n z) :
    Crossing (n+1) (z.1.1.1.1.1.2+1) (owners z) (labels (control z v b₁)) := by
  have q := owner_labels w.state.root.data
  refine ⟨Nat.succ_le_succ w.state.root.data.bound,q.classes R,classes_stage w h v,
    q.refines (marks_stage w h v) ?_,q.wooded w.state.root.data a⟩
  intro i
  apply w.guide.joined.mpr
  exact congrArg w.guide.pin (R.own (R.ofAxis i))

theorem crossing_after (w : Look R z P) (h : Denotes z n b₁) (v : Held.Frame F)
    (a : Bands.Ordered n z) :
    Crossing (n+1) (z.1.1.1.1.1.2+1) (owners (hopBack z)) (labels (control z v b₁)) := by
  have q := owner_labels w.next.root.data
  refine ⟨Nat.succ_le_succ w.state.root.data.bound,q.classes w.peel.hubs,classes_stage w h v,
    q.refines (marks_stage w h v) ?_,q.wooded (z:=hopBack z) w.next.root.data (a.hop w)⟩
  intro i
  exact congrArg Subtype.val (w.peel.parent i)

def Positioned (n : ℕ) (z : Cabinet F) (v : Held.Frame F) :=
  Holds (n+1) (z.1.1.1.1.1.2+1) (owners z) v

end

/-! Linear cost of producing physical instructions. This includes the pass for class sizes, the flag table and each of the two coordinate loops. -/
def charge (a : Control F) := (stops a:ℝ)+1

theorem charge_units (a : Control F) : 1 ≤ charge a ∧
    (stops a:ℝ) ≤ charge a ∧ (localCols a:ℝ) ≤ charge a :=
  ⟨le_add_of_nonneg_left (Nat.cast_nonneg _),le_add_of_nonneg_right zero_le_one,
    (Nat.cast_le.mpr (Nat.le_add_left (localCols a) (localRows a))).trans
      (le_add_of_nonneg_right zero_le_one)⟩

theorem fee_inward :
    Paid F (fun x : ℕ × Control F => x)
      (fun x => densify (stops x.2) (inwardSteps x.1 x.2)) (fun x => charge x.2) := by
  let X := ℕ × Control F
  let V := X × Mem Bool
  have h : Budget (fun x : X => charge x.2) := fun x => (charge_units _).1
  have a := Fixed.var (F:=F) (X:=X)
  have r := Fixed.var (F:=F) (X:=V)
  have j := Fixed.var (F:=F) (X:=V × ℕ)
  have y := Fixed.var (F:=F) (X:=(V × ℕ) × ℕ)
  have k := (a.snd.paid (fun x => x) h).seq
    (paid_modes _ h (fun x => (charge_units _).2.2))
  have l := fixed_two (d:=fun x : V × ℕ => entering x.1.1.2) j.fst.fst.fst
    (j.fst.fst.snd.seq fixed_rows) j.snd (fixed_enter y.fst.fst.fst.snd y.snd) j.fst.snd
  apply (Paid.input.pair k).seq
  exact (fixed_stops r.fst.snd).payTab
    (fixed_plain (.num 0) (.num 4) (.bit true) (.num 0) (.num 0) (.lit 0))
    l _ h (fun x => (charge_units x.2).2.1)

theorem fee_outward :
    Paid F (fun x : ℕ × Back F => x)
      (fun x => densify (stops x.2.1) (outwardSteps x.1 x.2)) (fun x => charge x.2.1) := by
  let X := ℕ × Back F
  let V := X × Mem Bool
  have h : Budget (fun x : X => charge x.2.1) := fun x => (charge_units _).1
  have a := Fixed.var (F:=F) (X:=X)
  have r := Fixed.var (F:=F) (X:=V)
  have j := Fixed.var (F:=F) (X:=V × ℕ)
  have y := Fixed.var (F:=F) (X:=(V × ℕ) × ℕ)
  have k := (a.snd.fst.paid (fun x => x) h).seq
    (paid_modes _ h (fun x => (charge_units _).2.2))
  have l := fixed_two (d:=fun x : V × ℕ => leaving x.1.1.2) j.fst.fst.fst
    (j.fst.fst.snd.fst.seq fixed_rows) j.snd (fixed_leave y.fst.fst.fst.snd y.snd) j.fst.snd
  apply (Paid.input.pair k).seq
  exact (fixed_stops r.fst.snd.fst).payTab
    (fixed_plain (.num 0) (.num 4) (.bit true) (.num 0) (.num 0) (.lit 0))
    l _ h (fun x => (charge_units x.2.1).2.1)

/-! Separate request and continuation tapes. The prefix depends only on the current plate and completed scan. The next owners and elapsed time enter only after the clock is read. -/
section
open Bands
variable {β : Fin n → Fin n} {slot : Mem ℕ}

def cutSize (a : Control F) := localCols a + localCols a
def leading (a : Control F) := cutSize a + stops a
def trailing (a : Control F) := stops a + cutSize a

def beforePart (t : ℕ) (a : Control F) :=
  sectionTape F t true (localCols a) (localRows a) (ownerList a.1) (labels a)

def afterPart (t : ℕ) (a : Control F) (y : Mem ℕ) :=
  sectionTape F t false (localCols a) (localRows a) y (labels a)

def requestTape (t : ℕ) (a : Control F) :=
  stitch (beforePart t a) (cutSize a) (inwardSteps t a)

def resumeTape (t : ℕ) (a : Back F) (y : Mem ℕ) :=
  stitch (outwardSteps t a) (stops a.1) (afterPart t a.1 y)

def eventTape (t : ℕ) (a : Back F) (y : Mem ℕ) :=
  stitch (requestTape t a.1) (leading a.1) (resumeTape t a y)

theorem beforePart_ok (w : Look R z P) (h : Denotes z n b₁) (v : Held.Frame F)
    (a : Bands.Ordered n z) (x : Positioned n z v₀) :
    let c := control z v b₁
    let Q := beforePart t c
    Valid Q v₀ (cutSize c) ∧
    Holds (n+1) (z.1.1.1.1.1.2+1) (labels c) (frames Q v₀ (cutSize c)) ∧
    values Q f (cutSize c) = f := by
  dsimp only [beforePart,cutSize]
  rw [(local_eq h v).1,(local_eq h v).2]
  exact (crossing_before w h v a).correct (o:=true) x

theorem afterPart_ok (w : Look R z P) (h : Denotes z n b₁) (v : Held.Frame F)
    (a : Bands.Ordered n z)
    (x : Holds (n+1) (z.1.1.1.1.1.2+1) (labels (control z v b₁)) v₀) :
    let c := control z v b₁
    let Q := afterPart t c (owners (hopBack z))
    Valid Q v₀ (cutSize c) ∧ Positioned n (hopBack z) (frames Q v₀ (cutSize c)) ∧
    values Q f (cutSize c) = f := by
  dsimp only [afterPart,cutSize]
  rw [(local_eq h v).1,(local_eq h v).2]
  exact (crossing_after w h v a).correct (o:=false) x

theorem request_ok (w : Look R z P) (h : Denotes z n b₁) (v : Held.Frame F)
    (a : Bands.Ordered n z) (x : Positioned n z v₀) :
    let c := control z v b₁
    Kept (n+1) (z.1.1.1.1.1.2+1) (labels c) (requestTape t c) v₀ (leading c) := by
  let c := control z v b₁
  have e := beforePart_ok (f:=fun _ _ => 0) (t:=t) w h v a x
  have l := enter_correct w h v
  have m : Kept (n+1) (z.1.1.1.1.1.2+1) (labels c) (beforePart t c) v₀ (cutSize c) :=
    ⟨e.1,e.2.1⟩
  apply m.join
  unfold inwardSteps
  rw [(local_eq h v).1,stops_eq h]
  exact m.final.both (classes_stage w h v) (modes_correct h v)
    ((marks_stage w h v).uses l) (l.rows w.state.root.data.bound) l.cols

theorem resume_ok (w : Look R z P) (h : Denotes z n b₁) (v : Held.Frame F)
    (a : Bands.Ordered n z) (r : ∀ i : Fin n, r₀ i.val = topValues z i.val)
    (x : Holds (n+1) (z.1.1.1.1.1.2+1) (labels (control z v b₁)) v₀) :
    let c := control z v b₁
    let Q := resumeTape t (backInput z v b₁ r₀) (owners (hopBack z))
    Valid Q v₀ (trailing c) ∧ Positioned n (hopBack z) (frames Q v₀ (trailing c)) := by
  have l := leave_correct w h v r
  have m : Kept (n+1) (z.1.1.1.1.1.2+1) (labels (control z v b₁))
      (outwardSteps t (backInput z v b₁ r₀)) v₀ (stops (control z v b₁)) := by
    rw [outwardSteps,show (backInput z v b₁ r₀).1 = control z v b₁ by rfl,(local_eq h v).1,stops_eq h]
    exact x.both (classes_stage w h v) (modes_correct h v)
      ((marks_stage w h v).uses l) (l.rows w.state.root.data.bound) l.cols
  have y := afterPart_ok (f:=fun _ _ => 0) (t:=t) w h v a m.final
  refine ⟨m.valid.join y.1,?_⟩
  dsimp only [trailing,resumeTape]
  rw [show (backInput z v b₁ r₀).1 = control z v b₁ by rfl,second_frames]
  exact y.2.1

end

end Uncut

end NR53.Phys
