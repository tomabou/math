import NR53.UncutInstructions
import NR53.SweepBoth
import NR53.SweepPilot
import NR53.FlexPass
import NR53.FlexBlocks
import NR53.FlexWork

/-! The pending coefficients before and after expiration have a common pivot. An axis can be left centered at that pivot throughout the clock stop. -/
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

theorem Directions.align (a : Directions m α c d) (g : Directions m α g₀ e) (l : j₀ ≤ n+1) :
    Aligned j₀ d e := by
  intro i u x
  cases i with
  | zero => exact False.elim (x (by rw [g.start]))
  | succ i =>
    let j : Fin n := ⟨i,Nat.lt_of_succ_lt_succ (u.trans_le l)⟩
    rw [g.entry j] at x ⊢
    have b : g₀ j ≠ 0 := x
    rw [a.entry j]
    simp only [pointer,ite_eq_right b]
    exact ⟨fun y => ite_eq_right y,by rw [a.entry];exact a.center j⟩

/-! Rectangular coordinates throughout both sequential passes. No agreement is needed on padded rows or entries outside the board. -/
theorem Depicts.localize {f' : Grid F} (g : Depicts m C c f)
    (h : ∀ i < m+1, ∀ j < n+1, f' i j = f i j) :
    Depicts m C c f' := by
  constructor
  · exact fun i => (h _ (Nat.succ_pos _) _ (Nat.succ_lt_succ i.isLt)).trans (g.source i)
  · exact fun i j l => (h _ (Nat.succ_lt_succ l) _ (Nat.succ_lt_succ j.isLt)).trans (g.value i j l)

theorem Directions.concrete (a : Directions m α g₀ d) (l : m ≤ n)
    (h : Depicts m C c (Held.after f d d)) :
    Depicts m C c (values (both t (m+1) d) f (m+1+(n+1))) :=
  h.localize fun _ u _ v => both_value (a.rows l) a.cols u v

theorem clock_table (w : Look R z P)
    (q : Uncut A root (piles n z) (Wedge.home R) D.B C M)
    (g : Depicts z.1.1.1.1.1.2 C D.c f) (a : Directions z.1.1.1.1.1.2 w.guide.stage.pin (closing w) d) :
    let f' := values (both t (z.1.1.1.1.1.2+1) d) f (z.1.1.1.1.1.2+1+(n+1))
    Depicts z.1.1.1.1.1.2 (rotate w.guide C) (w.guide.pullRow D.c) f' ∧
    Alarm.Between (armed z) f' := by
  have j := a.concrete (t:=t) w.state.root.data.bound (first_change w g a)
  exact ⟨j,before_clock w q j⟩

theorem new_table (w : Look R z P)
    (g : Depicts z.1.1.1.1.1.2 (rotate w.guide C) (w.guide.pullRow D.c) f)
    (a : Directions z.1.1.1.1.1.2 w.guide.stage.pin w.peel.coeff d) :
    Depicts (hopBack z).1.1.1.1.1.2 (jump w C) w.peel.family.c
      (values (both t (z.1.1.1.1.1.2+1) d) f (z.1.1.1.1.1.2+1+(n+1))) :=
  a.concrete w.state.root.data.bound (second_change w g a)

/-! Generate both instruction lists on demand from the compact scan output and the exposed stack entries. An explicit array of either list also has linear construction time. -/
def stops (a : Control F) :=
  ((reduced a).2.1+1) + ((reduced a).2.2.1+1)

theorem fixed_stops {a : X → Control F} (h : Fixed F a) :
    Fixed F (fun x => stops (a x)) := by
  have y := (h.seq fixed_reduced).snd
  exact (y.fst.inc (.num 1)).inc (y.snd.fst.inc (.num 1))

theorem stops_eq (h : Denotes z n b₁) (v : Held.Frame F) :
    stops (control z v b₁) = z.1.1.1.1.1.2+1+(n+1) := by rw [stops,reduced_eq h]

/-! Physical class numbers use a one-cell offset for the source. Every hub system has valid nontrivial classes, including the system obtained by merging and the one left after opening. -/
section
open Held.Online.Flex
variable {p₀ u₀ : Mem ℕ} {g₁ : Mem Bool}

section

structure Labels (α : Fin n → Fin n) (p : Mem ℕ) : Prop where
  zero : p 0 = 0
  axis : ∀ i : Fin n, p (i.val+1) = (α i).val+1

omit [Fintype U] in
theorem Labels.classes (r : Hubs D H) (q : Labels (Wedge.home r) p₀) :
    Classes (n+1) p₀ := by
  have v (i : Fin n) : Wedge.home r (Wedge.home r i) = Wedge.home r i := by
    unfold Wedge.home;rw [r.own]
  refine ⟨q.zero,?_,?_,?_,?_⟩
  · rintro (_|i) h
    · rw [q.zero];exact Nat.succ_pos _
    let j : Fin n := ⟨i,Nat.lt_of_succ_lt_succ h⟩
    rw [q.axis j];exact Nat.succ_lt_succ (Wedge.home r j).isLt
  · rintro (_|i) h
    · rw [q.zero,q.zero]
    let j : Fin n := ⟨i,Nat.lt_of_succ_lt_succ h⟩
    rw [q.axis j,q.axis,v]
  · rintro (_|i) h d
    · exact (d rfl).elim
    rw [q.axis ⟨i,Nat.lt_of_succ_lt_succ h⟩];exact Nat.succ_ne_zero _
  · rintro (_|i) h d
    · exact (d rfl).elim
    let j : Fin n := ⟨i,Nat.lt_of_succ_lt_succ h⟩
    obtain ⟨k,l⟩ := r.exists_tip (r.ofAxis j)
    have y : Wedge.home r (r.tip k) = Wedge.home r j := congrArg r.hub l
    refine ⟨(r.tip k).val+1,Nat.succ_lt_succ (r.tip k).isLt,?_⟩
    rw [q.axis j,q.axis,y]
    exact ⟨rfl,fun e => r.diff k ((Fin.ext (Nat.succ.inj e)).trans y.symm)⟩

theorem Labels.uses (l : Labels α p₀) (g : Directions m α c d) : Using (n+1) p₀ d := by
  rintro (_|i) h e
  · exact (e (by rw [g.start])).elim
  let j : Fin n := ⟨i,Nat.lt_of_succ_lt_succ h⟩
  rw [g.entry j] at e ⊢
  have x : c j ≠ 0 := e
  rw [l.axis j];simp [pointer,x]

def physicalKey (a : Control F) (i : ℕ) :=
  if i = 0 then 0 else stageKey (reduced a) (i-1)+1

def labels (a : Control F) :=
  tab 0 ((reduced a).2.2.1+1) (physicalKey a)

theorem marks_stage (w : Look R z P) (h : Denotes z n b₁) (v : Held.Frame F) :
    Labels w.guide.stage.pin (labels (control z v b₁)) := by
  let a := control z v b₁
  have l : (reduced a).2.2.1 = n := by unfold a;rw [reduced_eq h]
  constructor
  · rw [labels,tab_in _ _ (Nat.succ_pos _)];rfl
  intro i
  have g : i.val+1 < (reduced a).2.2.1+1 := by rw [l];exact Nat.succ_lt_succ i.isLt
  rw [labels,tab_in _ _ g,physicalKey,ite_eq_right (Nat.succ_ne_zero _),Nat.add_sub_cancel]
  exact congrArg Nat.succ (reduced_head w h v i)

end

/-! The size flags used to select the physical instruction are computed from the scan result, even for groups not involved in an opening. -/
section

def localRows (a : Control F) := (reduced a).2.1+1
def localCols (a : Control F) := (reduced a).2.2.1+1

def modes (a : Control F) :=
  Held.Online.Flex.flags (localCols a) (labels a) (Held.Online.Flex.tally (localRows a) (labels a) (localCols a))

theorem local_eq (h : Denotes z n b₁) (v : Held.Frame F) :
    localRows (control z v b₁) = z.1.1.1.1.1.2+1 ∧ localCols (control z v b₁) = n+1 := by
  rw [localRows,localCols,reduced_eq h];exact ⟨rfl,rfl⟩

theorem modes_correct (h : Denotes z n b₁) (v : Held.Frame F) :
    Flags (n+1) (labels (control z v b₁)) (modes (control z v b₁)) := by
  unfold modes
  rw [(local_eq h v).2]
  exact flags_correct

theorem classes_stage (w : Look R z P) (h : Denotes z n b₁) (v : Held.Frame F) :
    Classes (n+1) (labels (control z v b₁)) :=
  Labels.classes w.parts (marks_stage w h v)

theorem fixed_numbers {a : X → Control F} {i : X → ℕ}
    (l : Fixed F a) (u : Fixed F i) :
    Fixed F (fun x => physicalKey (a x) (i x)) :=
  Fixed.by_test (u.eq (.num 0)) (.num 0)
    ((fixed_stageKey (l.seq fixed_reduced) (u.dec (.num 1))).inc (.num 1))

theorem fixed_rows : Fixed F (localRows (F:=F)) :=
  fixed_reduced.snd.fst.inc (.num 1)

theorem fixed_cols : Fixed F (localCols (F:=F)) :=
  fixed_reduced.snd.snd.fst.inc (.num 1)

variable {I : Type*} {T : I → ℝ}
theorem paid_labels (x : I → Control F) (v : Budget T) (l : ∀ i, (localCols (x i):ℝ) ≤ T i) :
    Paid F x (fun i => labels (x i)) T :=
  fixed_cols.payTab (.num 0) (fixed_numbers Fixed.left Fixed.right) x v l

theorem paid_modes (x : I → Control F) (v : Budget T) (l : ∀ i, (localCols (x i):ℝ) ≤ T i) :
    Paid F x (fun i => modes (x i)) T :=
  (Paid.input.pair (paid_labels x v l)).seq
    (paid_survey (Fixed.left.seq fixed_rows) (Fixed.left.seq fixed_cols) Fixed.right _ v l)

end

/-! The names needed for transfer are read from the owner field of a plate. Neither the physical matrix nor a stack of row vectors is required. -/
section

def nameAt (b : Mem ℕ) (i : ℕ) : ℕ := if i = 0 then 0 else b (i-1)+1
def names (n : ℕ) (b : Mem ℕ) := tab 0 (n+1) (nameAt b)

def owners (z : Cabinet F) := names z.1.1.1.1.1.1 z.1.1.1.1.2.1
def ownerList (a : Dock F) := names a.1.2.1.1 a.1.2.2.2

theorem owner_labels (a : InputOK R z.1.1.1.1) :
    Labels (Wedge.home R) (owners z) := by
  constructor
  · rw [owners,names,tab_in _ _ (Nat.succ_pos _)];rfl
  intro i
  have h := i.isLt.trans_eq a.length.symm
  rw [owners,names,tab_in _ _ (Nat.succ_lt_succ h),nameAt,ite_eq_right (Nat.succ_ne_zero _),
    Nat.succ_sub_one,a.hub]
  rfl

theorem fixed_nameAt {b : X → Mem ℕ} {i : X → ℕ} (y : Fixed F b) (h : Fixed F i) :
    Fixed F (fun x => nameAt (b x) (i x)) :=
  Fixed.by_test (h.eq (.num 0)) (.num 0) ((y.get (h.dec (.num 1))).inc (.num 1))

variable {I : Type*} {T : I → ℝ}
theorem paid_names {n : X → ℕ} {b : X → Mem ℕ}
    (g : Fixed F n) (q : Fixed F b) (x : I → X) (h : Budget T) (y : ∀ i, ((n (x i)+1:ℕ):ℝ) ≤ T i) :
    Paid F x (fun i => names (n (x i)) (b (x i))) T :=
  (g.inc (.num 1)).payTab (.num 0) (fixed_nameAt (Fixed.left.seq q) Fixed.right) x h y

end

end

end Uncut

end NR53.Phys
