import NR53.TieLabSpliceAddress

/-! Every interval remains nonempty and homogeneous after concatenation. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Forest.Splice
open Finset Matrix Module Skew Front Wedge Wedge.Spin Phys Classical
open Phys.Reader Branched Branched.Refill Postorder Postorder.Split Contacts.Remap Observed
variable {F : Type} [Field F] [DecidableEq F] {n m c l k o d i j a b : ℕ}
  {ι : Type*} {T : ι → ℝ} {Q : ι → ℕ} {u : Postorder.Split.Table}
  {y : Refill.File F} {vr : Fast.Ranges} {labels : Mem ℕ} {fees : Mem ℤ}
  {e : Fin m ↪ Fin n} {κ : Replace.Packet F}
open Wedge.Spin.Crop
variable {X Y : Type} {α β : Mem X} {u₀ : ι → X}
variable {x y z : Strip F} {κ₀ κ₁ : Replace.Packet F} {s g : ℕ}

section
variable (v : Sound n x) (w : Sound n y)

include v w

theorem cut_step (u : k < x.2.1.1+y.2.1.1) :
    cut (join x y).2.1 k < cut (join x y).2.1 (k+1) := by
  rcases lt_or_ge k x.2.1.1 with h|h
  · rw [cut_left _ h.le,cut_left _ (show k+1 ≤ _ from h)]
    exact v.blocks.step _ h
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  have b : k < y.2.1.1 := Nat.lt_of_add_lt_add_left u
  rw [cut_right v w b.le,Nat.add_assoc x.2.1.1,cut_right v w (show k+1 ≤ _ from b)]
  exact Nat.add_lt_add_left (w.blocks.step _ b) _

theorem right_slot (b : k < y.2.1.1)
    (l : cut (join x y).2.1 (x.2.1.1+k) ≤ o) (t : o < cut (join x y).2.1 (x.2.1.1+k+1)) :
    ∃ m, o = x.1.1+m ∧ cut y.2.1 k ≤ m ∧ m < cut y.2.1 (k+1) := by
  rw [cut_right v w b.le] at l
  rw [Nat.add_assoc,cut_right v w (show k+1 ≤ _ from b)] at t
  exact ⟨o-x.1.1,by omega,by omega,by omega⟩

theorem blocks :
    Runs.Blocks (join x y).1.1 (fun j => ((join x y).1.2.1.2 j).1) (join x y).2.1 := by
  refine ⟨(cut_left y (Nat.zero_le _)).trans v.blocks.zero,?_,fun _ b => cut_step v w b,?_⟩
  · exact (cut_right v w le_rfl).trans (congrArg (x.1.1 + ·) w.blocks.last)
  intro k u o l t
  change k < x.2.1.1+y.2.1.1 at u
  rcases lt_or_ge k x.2.1.1 with h|h
  · rw [cut_left _ h.le] at l
    rw [cut_left _ (show k+1 ≤ _ from h)] at t
    rw [flag_left _ (t.trans_le (v.blocks.upper h)),tip_left _ h,
      flag_left _ (v.blocks.room h)]
    exact v.blocks.same _ h _ l t
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  have b : k < y.2.1.1 := Nat.lt_of_add_lt_add_left u
  obtain ⟨m,rfl,g,d⟩ := right_slot v w b l t
  rw [flag_right _ (d.trans_le (w.blocks.upper b)),tip_right v w b,
    flag_right _ (w.blocks.room b)]
  exact w.blocks.same _ b _ g d

end

/-! Candidate positions remain valid even for a block that spans a whole replacement packet. -/
theorem Sound.join (v : Sound n x) (w : Sound n y) : Sound n (Splice.join x y) := by
  refine ⟨v.width,Splice.blocks v w,?_⟩
  intro k u o l t i e p h
  change k < x.2.1.1+y.2.1.1 at u
  change i < x.1.2.1.1 at e
  change (Splice.join x y).2.2 (k*x.1.2.1.1+i) = o
  rcases lt_or_ge k x.2.1.1 with a|a
  · rw [cut_left _ a.le] at l
    rw [cut_left _ (show k+1 ≤ _ from a)] at t
    have q := t.trans_le (v.blocks.upper a)
    rw [flag_left _ q] at p
    rw [vec_left _ q] at h
    rw [pos_left _ a e]
    exact v.tracks _ a _ l t _ e p h
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le a
  have b : k < y.2.1.1 := Nat.lt_of_add_lt_add_left u
  obtain ⟨m,rfl,g,d⟩ := right_slot v w b l t
  have q := d.trans_le (w.blocks.upper b)
  rw [flag_right _ q] at p
  rw [vec_right _ q] at h
  have f : i < y.1.2.1.1 := e.trans_eq (v.width.trans w.width.symm)
  rw [pos_right v w b e,w.tracks _ b _ g d _ f p h]

/-! A contiguous block of records in the output has its own certificate independent of the other pieces. -/
section

structure Covers (κ κ' : Replace.Packet F) (d : ℕ) : Prop where
  room : d+κ.1 ≤ κ'.1
  flags : ∀ o < κ.1, κ'.2.1.2 (d+o) = κ.2.1.2 o
  vectors : ∀ o < κ.1, κ'.2.2 (d+o) = κ.2.2 o

theorem cover_tail (x y : Strip F) : Covers y.1 (join x y).1 x.1.1 :=
  ⟨le_rfl,fun _ t => flag_right _ t,fun _ t => vec_right _ t⟩

variable (v : Covers κ κ₀ d)
include v

theorem Covers.later (b : Strip F) (x : Strip F) (e : x.1 = κ₀) :
    Covers κ (join x b).1 d := by
  subst κ₀
  have l (o) (t : o < κ.1) : d+o < x.1.1 := (Nat.add_lt_add_left t _).trans_le v.room
  exact ⟨v.room.trans (Nat.le_add_right _ _),fun _ t => (flag_left b (l _ t)).trans (v.flags _ t),
    fun _ t => (vec_left b (l _ t)).trans (v.vectors _ t)⟩

theorem Covers.cell (h : o < κ.1) : CopyCell n κ o κ₀ (d+o) := by
  have w := (Nat.add_lt_add_left h d).trans_le v.room
  have t := v.flags o h
  refine ⟨w,?_,congrArg (fun y => y.2.2.2.1) t,congrArg (fun y => y.2.2.1) t,
    congrArg Prod.fst t,?_⟩
  · intro i
    change (κ₀.2.1.2 (d+o)).2.2.2.2 i.val = true ↔ (κ.2.1.2 o).2.2.2.2 i.val = true
    rw [t]
  funext i
  change rectangle κ₀.1 n κ₀.2.2 (d+o) i.val = rectangle κ.1 n κ.2.2 o i.val
  rw [rectangle_in _ w i.isLt,rectangle_in _ h i.isLt,v.vectors _ h]

theorem Covers.copy (u : Copies n κ₁ c κ 0 l) : Copies n κ₁ c κ₀ d l := by
  intro o t
  have h := u _ t
  rw [Nat.zero_add] at h
  have y := v.cell (n:=n) h.bound
  exact ⟨y.bound,fun i => (y.area i).trans (h.area i),y.time.trans h.time,y.base.trans h.base,
    y.pin.trans h.pin,y.row.trans h.row⟩

end

/-! A complete embedded archive at offset zero is still embedded at its final output offset. -/
theorem Covers.insert (v : Covers κ κ₀ d)
    (u : Back.Inserted e (orderTag n κ) (orderTag m κ₁) 0) :
    Back.Inserted e (orderTag n κ₀) (orderTag m κ₁) d := by
  have b : 0+κ₁.1 ≤ κ.1 := u.size
  rw [Nat.zero_add] at b
  have h (o) (t : o < κ₁.1) := v.cell (n:=n) (t.trans_le b)
  refine ⟨(Nat.add_le_add_left b d).trans v.room,?_,?_,?_,?_,?_,?_⟩
  · intro o t i
    have z := u.area _ t i
    rw [Nat.zero_add] at z
    exact ((h o t).area _).trans z
  · intro o t i w
    have z := u.internal _ t i
    rw [Nat.zero_add] at z
    exact z (((h o t).area _).mp w)
  · intro o t
    have z := u.time _ t
    rw [Nat.zero_add] at z
    exact (h o t).time.trans z
  · intro o t
    have z := u.base _ t
    rw [Nat.zero_add] at z
    exact (h o t).base.trans z
  · intro o t j w
    have z := u.pin _ t j w
    rw [Nat.zero_add] at z
    exact (h o t).pin.trans z
  intro o t
  have z := u.row _ t
  rw [Nat.zero_add] at z
  exact (h o t).row.trans z

/-! The exact output offset of any input strip is its prefix sum of node counts. -/
section
variable {series : Mem (Strip F)}

def form (n : ℕ) (series : Mem (Strip F)) := scan (vacant F n) (fun i z => join z (series i))

def offset (series : Mem (Strip F)) (k : ℕ) := ∑ i ∈ Finset.range k, (series i).1.1
def pages (series : Mem (Strip F)) (k : ℕ) := ∑ i ∈ Finset.range k, (series i).2.1.1

theorem offset_add (series : Mem (Strip F)) (k : ℕ) :
    offset series (k+1) = offset series k + (series k).1.1 := Finset.sum_range_succ .. 

theorem offset_mono (series : Mem (Strip F)) : Monotone (offset series) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [offset_add]
  exact Nat.le_add_right _ _

theorem bounds (n : ℕ) (series : Mem (Strip F)) (k : ℕ) :
    (form n series k).1.1 = offset series k ∧ (form n series k).2.1.1 = pages series k := by
  induction k with
  | zero => simp [form,scan,vacant,offset,pages]
  | succ k ih =>
    change (form n series k).1.1+(series k).1.1 = _ ∧
      (form n series k).2.1.1+(series k).2.1.1 = _
    rw [ih.1,ih.2,offset_add]
    exact ⟨rfl,(sum_range_succ ..).symm⟩

theorem sound (v : ∀ i < l, Sound n (series i)) : Sound n (form n series l) := by
  induction l with
  | zero => exact sound_vacant
  | succ l ih =>
    exact (ih (fun i h => v _ (Nat.lt_succ_of_lt h))).join (v _ (Nat.lt_succ_self _))

theorem covers (n : ℕ) (series : Mem (Strip F)) (h : k < l) :
    Covers (series k).1 (form n series l).1 (offset series k) := by
  induction l,h using Nat.le_induction with
  | base =>
    rw [← (bounds n series k).1]
    exact cover_tail _ _
  | succ l _ ih => exact ih.later (series l) (form n series l) rfl

/-! An append pays for the newly written records, the cuts and the candidate table. -/
def fee (x : Strip F) : ℝ :=
  (x.1.1:ℝ) + ((x.2.1.1:ℝ)+1)*((x.1.2.1.1:ℝ)+1)

theorem limits (x : Strip F) : 1 ≤ fee x ∧ (x.1.1:ℝ) ≤ fee x ∧
    (x.2.1.1:ℝ) ≤ fee x ∧ (x.1.2.1.1:ℝ) ≤ fee x ∧
      ((x.2.1.1*x.1.2.1.1:ℕ):ℝ) ≤ fee x := by
  unfold fee
  rw [Nat.cast_mul]
  have t := Nat.cast_nonneg (α:=ℝ) x.1.1
  have u := Nat.cast_nonneg (α:=ℝ) x.2.1.1
  have l := Nat.cast_nonneg (α:=ℝ) x.1.2.1.1
  have g := mul_nonneg u l
  constructor
  · nlinarith
  refine ⟨le_add_of_nonneg_right (by positivity),?_,?_,?_⟩ <;> nlinarith

theorem issued_le (r : Relay.Request F) :
    fee (publish (Relay.run r)) ≤ Relay.price r := by
  change (Relay.count r:ℝ) + ((r.1.2.2:ℝ)+1)*((r.2.1:ℝ)+1) ≤ _
  unfold Relay.price
  apply add_le_add _ le_rfl
  exact (le_add_of_nonneg_right zero_le_one).trans
    (le_mul_of_one_le_right (by positivity) (by simp))

theorem vacant_le (n : ℕ) : fee (vacant F n) = (n:ℝ)+1 := by
  simp [fee,vacant]

/-! Each appended scalar or opaque record handle is paid for by the write loop. -/
theorem paid_join (a : ι → Strip F × Strip F) :
    Paid F a (fun i => join (a i).1 (a i).2) (fun i => fee (a i).2) := by
  have h (i) := limits (a i).2
  have t : Budget (fun i => fee (a i).2) := fun _ => (h _).1
  have z := Fixed.var (F:=F) (X:=Strip F × Strip F)
  have w := Fixed.var (F:=F) (X:=(Strip F × Strip F) × ℕ)
  have x := z.fst
  have y := z.snd
  have flags := pay_write (val:=fun p : Strip F × Strip F => p.2.1.2.1.2) a t (fun i => (h i).2.1)
    x.fst.snd.fst.snd x.fst.fst y.fst.fst (w.fst.snd.fst.snd.fst.snd.get w.snd)
  have vectors := pay_write (val:=fun p : Strip F × Strip F => p.2.1.2.2) a t (fun i => (h i).2.1)
    x.fst.snd.snd x.fst.fst y.fst.fst (w.fst.snd.fst.snd.snd.get w.snd)
  have cuts := pay_write (val:=fun p : Strip F × Strip F => addCut p.1 p.2) a t (fun i => (h i).2.2.1)
    x.snd.fst.snd (x.snd.fst.fst.inc (.num 1)) y.snd.fst.fst
    ((Fixed.num 0).pair (w.fst.fst.fst.fst.inc
      (w.fst.snd.snd.fst.snd.get (w.snd.inc (.num 1))).snd))
  have pos := pay_write (val:=fun p : Strip F × Strip F => addPos p.1 p.2) a t (fun i => (h i).2.2.2.2)
    x.snd.snd (x.snd.fst.fst.times x.fst.snd.fst.fst) (y.snd.fst.fst.times y.fst.snd.fst.fst)
    (w.fst.fst.fst.fst.inc (w.fst.snd.snd.snd.get w.snd))
  have m := (x.fst.fst.inc y.fst.fst).paid a t
  have n := (x.snd.fst.fst.inc y.snd.fst.fst).paid a t
  exact (m.pair (((x.fst.snd.fst.fst.paid a t).pair flags).pair vectors)).pair
    ((n.pair cuts).pair pos)

/-! Each computed top component writes its translated tape and overwrites only its own global prices and partner rows. -/
abbrev Answer (F : Type) := Strip F × Mem ℤ × Sparse.Diagonal F
abbrev Patch (F : Type) := Strip F × Mem Bool × Mem ℤ × Sparse.Diagonal F

def empty (F : Type) [Field F] (n : ℕ) : Patch F :=
  (vacant F n,fun _ => false,fun _ => 0,fun _ => (0,0,0))
def original (F : Type) [Field F] (n : ℕ) (fees : Mem ℤ) : Answer F :=
  (vacant F n,fees,tab (0,0,0) n (fun i => (i,1,0)))
def change (x : Answer F) (p : Patch F) : Answer F :=
  (join x.1 p.1,
    tab 0 p.1.1.2.1.1 (fun i => if p.2.1 i then p.2.2.1 i else x.2.1 i),
    tab (0,0,0) p.1.1.2.1.1 (fun i => if p.2.1 i then p.2.2.2 i else x.2.2 i))
def loop (n : ℕ) (fees : Mem ℤ) (r : Mem (Patch F)) :=
  scan (original F n fees) (fun k x => change x (r k))

theorem tape_eq (n : ℕ) (fees : Mem ℤ) (r : Mem (Patch F)) (k : ℕ) :
    (loop n fees r k).1 = form n (fun i => (r i).1) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change join (loop n fees r k).1 (r k).1 = join (form _ _ _) _
    rw [ih]

/-! Single-writer semantics for the two arrays updated while concatenating component tapes. -/
section
variable {r : Mem (Patch F)} {p : Patch F} {v : Answer F}

theorem written (x : Answer F) (w : i < p.1.1.2.1.1) (h : p.2.1 i = true) :
    (change x p).2.1 i = p.2.2.1 i ∧ (change x p).2.2 i = p.2.2.2 i := by
  simp only [change,tab_in _ _ w,h,ite_true,and_self]

theorem old_value (x : Answer F) (w : i < p.1.1.2.1.1) (h : p.2.1 i ≠ true) :
    (change x p).2.1 i = x.2.1 i ∧ (change x p).2.2 i = x.2.2 i := by
  simp only [change,tab_in _ _ w,ite_eq_right h,and_self]

theorem stable (h : j ≤ l) (u : ∀ k < l, j ≤ k → i < (r k).1.1.2.1.1 ∧ (r k).2.1 i ≠ true) :
    (loop n fees r l).2.1 i = (loop n fees r j).2.1 i ∧
    (loop n fees r l).2.2 i = (loop n fees r j).2.2 i := by
  induction l,h using Nat.le_induction with
  | base => exact ⟨rfl,rfl⟩
  | succ l t ih =>
    have b := u _ (Nat.lt_succ_self _) t
    have d := old_value (loop n fees r l) b.1 b.2
    have z := ih (fun k e => u _ (Nat.lt_succ_of_lt e))
    exact ⟨d.1.trans z.1,d.2.trans z.2⟩

theorem unused (w : i < n) (g : ∀ k < l, Sound n (r k).1)
    (v : ∀ k < l, (r k).2.1 i ≠ true) :
    (loop n fees r l).2.1 i = fees i ∧ (loop n fees r l).2.2 i = (i,1,0) := by
  have h := stable (n:=n) (fees:=fees) (r:=r) (i:=i) (Nat.zero_le l)
    (fun k b _ => ⟨w.trans_eq (g _ b).width.symm,v _ b⟩)
  exact ⟨h.1,h.2.trans (tab_in (0,0,0) (fun i => (i,(1:F),(0:F))) w)⟩

theorem applied (w : i < n) (g : ∀ k < l, Sound n (r k).1)
    (h : j < l) (u : (r j).2.1 i = true)
    (v : ∀ k < l, j < k → (r k).2.1 i ≠ true) :
    (loop n fees r l).2.1 i = (r j).2.2.1 i ∧ (loop n fees r l).2.2 i = (r j).2.2.2 i := by
  have y := stable (n:=n) (fees:=fees) (r:=r) (i:=i) h
    (fun k b d => ⟨w.trans_eq (g _ b).width.symm,v _ b d⟩)
  have b := written (loop n fees r j) (w.trans_eq (g _ h).width.symm) u
  exact ⟨y.1.trans b.1,y.2.trans b.2⟩

/-! Execute each state update with two scalar arrays and one append. -/
theorem paid_change (a : ι → Answer F × Patch F) :
    Paid F a (fun i => change (a i).1 (a i).2) (fun i => fee (a i).2.1) := by
  have h (i) := limits (a i).2.1
  have t : Budget (fun i => fee (a i).2.1) := fun _ => (h _).1
  have z := Fixed.var (F:=F) (X:=Answer F × Patch F)
  have w := Fixed.var (F:=F) (X:=(Answer F × Patch F) × ℕ)
  have n := z.snd.fst.fst.snd.fst.fst
  have y := w.fst.snd.snd
  have u := y.fst.get w.snd
  have c := n.payTab (.int 0) (u.branch (y.snd.fst.get w.snd)
    (w.fst.fst.snd.fst.get w.snd)) a t (fun i => (h i).2.2.2.1)
  have d := n.payTab ((Fixed.num 0).pair ((Fixed.lit 0).pair (.lit 0)))
    (u.branch (y.snd.snd.get w.snd) (w.fst.fst.snd.snd.get w.snd)) a t
    (fun i => (h i).2.2.2.1)
  have j := ((z.fst.fst.pair z.snd.fst).paid a t).seq (paid_join _)
  exact j.pair (c.pair d)

theorem paid_original (a : ι → ℕ × Mem ℤ) (t : Budget T)
    (b : ∀ i, ((a i).1:ℝ) ≤ T i) :
    Paid F a (fun i => original F (a i).1 (a i).2) T := by
  have z := Fixed.var (F:=F) (X:=ℕ × Mem ℤ)
  have w := Fixed.var (F:=F) (X:=(ℕ × Mem ℤ) × ℕ)
  have c := z.fst.payTab ((Fixed.num 0).pair ((Fixed.lit 0).pair (.lit 0)))
    (w.snd.pair ((Fixed.lit 1).pair (.lit 0))) a t b
  exact ((z.fst.paid a t).seq (paid_vacant _ t)).pair (Paid.input.snd.pair c)

/-! The observation loop charges each actual local program once, at its own parameter values. -/
theorem paced {a : ι → X} {n l : ι → ℕ} {init : ι → Mem ℤ} {r : ι → Mem (Patch F)}
    {U : ι → ℕ → ℝ} (t : Budget T)
    (b : ∀ i, (n i:ℝ) ≤ T i) (r₀ : ∀ i, ∑ k ∈ Finset.range (l i), U i k ≤ T i)
    (g : ∀ i k, k < l i → fee (r i k).1 ≤ U i k)
    (prep : Paced F a (fun i => (n i,init i)) T Q) (count : Paced F a l T Q)
    (act : Paced F (fun j : Tick l => (a j.1,j.2.val)) (fun j => r j.1 j.2.val)
      (fun j => U j.1 j.2.val) (fun j => Q j.1)) :
    Paced F a (fun i => loop (n i) (init i) (r i) (l i)) T Q := by
  let s := fun i => loop (n i) (init i) (r i)
  have h (i k) (u : k < l i) := (limits _).1.trans (g i k u)
  refine Paced.amortized (s:=s) (U:=U) t h 1 (by simpa using r₀) count
    (prep.thenPaid (paid_original _ t b)) ?_
  let x := fun j : Tick l => ((a j.1,j.2.val),s j.1 j.2.val)
  have z := Paced.input (F:=F) (a:=x) (T:=fun j => U j.1 j.2.val) (Q:=fun j => Q j.1)
  exact (z.snd.pair (z.fst.seq act)).thenPaid ((paid_change _).mono
    (fun j => g _ _ j.2.isLt))

/-! Old cut addresses map monotonically to their new offsets. The auxiliary function on all addresses is used only in the proof. -/
section
variable {pins : Mem ℕ}

def coord (series : Mem (Strip F)) (u : Postorder.Split.Table) (o : ℕ) :=
  offset series (Fast.zone u o)

theorem zone_low (z : Runs.Blocks l pins u) (o : ℕ) : cut u (Fast.zone u o) ≤ o := by
  rcases (Fast.zone u o).eq_zero_or_pos with h|h
  · rw [h,z.zero];exact Nat.zero_le _
  exact (Fast.zone_spec u o).2.2 h

theorem ordered (z : Runs.Blocks l pins u) : Monotone (Fast.zone u) := by
  intro i j h
  by_contra! f
  have d := (Fast.zone_spec u i).1
  have b := (Fast.zone_spec u j).2.1 (f.trans_le d)
  exact b.not_ge ((z.mono f d).trans ((zone_low z _).trans h))

theorem zone_cut (z : Runs.Blocks l pins u) (b : k ≤ u.1) :
    Fast.zone u (cut u k) = k := by
  obtain ⟨d,y,_⟩ := Fast.zone_spec u (cut u k)
  rcases lt_trichotomy (Fast.zone u (cut u k)) k with g|g|g
  · exact ((y (g.trans_le b)).not_ge (z.mono g b)).elim
  · exact g
  exact ((z.step _ (g.trans_le d)).not_ge ((z.mono g d).trans (zone_low z _))).elim

theorem coord_monotone (z : Runs.Blocks l pins u) : Monotone (coord series u) :=
  (offset_mono _).comp (ordered z)

theorem coord_cut (z : Runs.Blocks l pins u) (b : k ≤ u.1) :
    coord series u (cut u k) = offset series k := by rw [coord,zone_cut z b]

theorem coord_zero (z : Runs.Blocks l pins u) : coord series u 0 = 0 :=
  (congrArg (coord series u) z.zero.symm).trans
    ((coord_cut z (Nat.zero_le _)).trans (by simp [offset]))

theorem coord_last (z : Runs.Blocks l pins u) :
    coord series u l = (form n series u.1).1.1 := by
  rw [← z.last,coord_cut z le_rfl,(bounds ..).1]

end

end

end

end NR53.Repair.Actual.Forest.Splice
