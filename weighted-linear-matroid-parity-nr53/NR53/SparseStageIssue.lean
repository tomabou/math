import NR53.SparseIssueRun
import NR53.FlexChange

/-! One direction of a transfer block can be driven from the two current ledgers and the changed addresses. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Phys.Uncut.Timeline.Track
open Finset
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

def ledgerData (n m t : ℕ) (b o : Bool) (p u : Mem ℕ) (e : Series) :=
  ((n,m),(t,b,o),register n m p u,e)

structure Line (a : Track F) (s n m t : ℕ) (b o : Bool) (p u : Mem ℕ) (e : Series) : Prop where
  pos : 0 < n
  width : n ≤ a.cols
  fit : s+n ≤ a.pos a.stops
  cr : Crossing n m p u
  delta : covered n p u e
  same : ∀ j < n, a.tape (s+j) = series F t b o n m p u j

theorem Line.buffer (h : Line a s n m t b o p u e) :
    Buffer a s (suspects n p u e) (series F t b o n m p u) := by
  refine ⟨h.pos,suspects_bound h.cr.fine h.cr.coarse h.delta.1,h.fit,?_,?_,h.same⟩
  · intro j z q
    rw [h.same j z] at q
    exact suspect_series h.cr h.delta z q
  intro j z
  have l := h.same 0 h.pos
  rw [Nat.add_zero] at l
  rw [h.same j z,l,stamp_series,stamp_series]

theorem Line.output (h : Line a s n m t b o p u e) (l : j < n) :
    a.tape (s+j) = action F t b o (span m n b) (register n m p u) j :=
  (h.same j l).trans (census_command h.cr l).symm

theorem Line.fee (h : Line a s n m t b o p u e) (l : j < n) :
    (allocation (span m n b) o (register n m p u) j:ℝ) ≤ a.checked δ (s+j) := by
  have d : span m n b ≤ n := by cases b; exact le_rfl; exact h.cr.size
  exact alloc_check ((Nat.add_lt_add_left l _).trans_le h.fit)
    (d.trans h.width) (h.output l)

abbrev LedgerData := (ℕ × ℕ) × (ℕ × Bool × Bool) × Charts × Series

theorem line_emitter (h : ∀ i, Line (A i) (S i) (N i) (M i) (D i) b o (P i) (U i) (E i)) :
    Emitter A S (fun i => suspects (N i) (P i) (U i) (E i))
      (fun i => ledgerData (N i) (M i) (D i) b o (P i) (U i) (E i)) δ := by
  let K := Tick N
  let Z := fun j : K => (ledgerData (N j.1) (M j.1) (D j.1) b o (P j.1) (U j.1) (E j.1),j.2.val)
  have x := Fixed.var (F:=F) (X:=LedgerData × ℕ)
  have g := x.fst.snd.fst
  have a := g.snd.fst.branch x.fst.fst.snd x.fst.fst.fst
  have r : Budget (fun j : K => (A j.1).checked δ (S j.1+j.2.val)) := fun _ => checked_one ..
  have q := paid_action g.fst g.snd.fst g.snd.snd a x.fst.snd.snd.fst x.snd Z r
    (fun j => (h j.1).fee j.2.isLt)
  exact q.congr fun j => ((h j.1).output j.2.isLt).symm

/-! The charge includes the construction of both key lists, both class tests, any mask writes, sorting and matrix updates. -/
theorem paid_transfer (d : 0 < δ) (v : ∀ i, (A i).Sound)
    (h : ∀ i, Line (A i) (S i) (N i) (M i) (D i) b o (P i) (U i) (E i))
    (l : ∀ i, (A i).bufferCharge δ (S i) (suspects (N i) (P i) (U i) (E i)) ≤ T i)
    (c : Paid F y (fun i => ledgerData (N i) (M i) (D i) b o (P i) (U i) (E i)) T)
    (w : Paid F y (fun i => (A i).window) T)
    (g : Paid F y (fun i => (A i).desk (S i)) T) :
    Paid F y (fun i => (A i).desk (S i+N i)) T := by
  have t : Budget T := fun i => slot_one.trans (l i)
  have u (i) : (↑((E i).1+(E i).1):ℝ) ≤ T i :=
    (Nat.cast_le.mpr (Nat.le_succ _)).trans ((packet_le ..).trans (l i))
  have z := Fixed.var (F:=F) (X:=LedgerData)
  have p := z.snd.snd.fst.fst
  have r := c.seq (paid_suspects z.fst.fst p.fst p.snd z.snd.snd.snd _ t u)
  exact paid_issue d v (fun i => (h i).buffer) l r c w g (line_emitter h)

/-! One list of nonzero offsets covers both halves of a shear block, even for unequal row and column counts. -/
section
variable {f : Held.Offset F} {g : Mem Bool} {B : I → Held.Offset F} {G : I → Mem Bool}

def dualIndex (m : ℕ) (e : Series) (k : ℕ) :=
  if k < e.1 then e.2 k else m+e.2 (k-e.1)

def dualList (n m : ℕ) (e : Series) : Packet :=
  (m+n,e.1+e.1,tab 0 (e.1+e.1) (dualIndex m e))

theorem dual_bound (h : Bounded n e) :
    Bounded (m+n) (dualList n m e).2 := by
  intro j r
  change j < e.1+e.1 at r
  change tab 0 _ _ j < _
  rw [tab_in _ _ r,dualIndex]
  split
  next l => exact (h _ l).trans_le (Nat.le_add_left ..)
  exact Nat.add_lt_add_left (h _ (by omega)) _

theorem dual_mem (h : j ∈ members e) :
    j ∈ members (dualList n m e).2 ∧ m+j ∈ members (dualList n m e).2 := by
  obtain ⟨i,y,rfl⟩ := mem_image.mp h
  have k := mem_range.mp y
  have g : i < e.1+e.1 := by omega
  have h : e.1+i < e.1+e.1 := by omega
  constructor
  · refine mem_image.mpr ⟨i,mem_range.mpr g,?_⟩
    change tab 0 _ _ _ = _
    rw [tab_in _ _ g,dualIndex,ite_eq_left k]
  refine mem_image.mpr ⟨_,mem_range.mpr h,?_⟩
  change tab 0 _ _ _ = _
  rw [tab_in _ _ h,dualIndex,ite_eq_right (by omega),Nat.add_sub_cancel_left]

theorem single_zero (d : (f j).2 = 0) : tag (single t b f g j) = 4 := by
  unfold single Flex.choose instr
  simp only [d,ite_true]
  split <;> rfl

theorem two_stamp : time (two t m f g j) = t := by
  unfold two stitch single Flex.choose instr
  split_ifs <;> rfl

structure Shears (a : Track F) (s n m t : ℕ) (f : Held.Offset F) (g : Mem Bool) (e : Series) : Prop where
  pos : 0 < m+n
  sub : m ≤ n
  fit : s+(m+n) ≤ a.pos a.stops
  bound : Bounded n e
  delta : ∀ j < n, (f j).2 ≠ 0 → j ∈ members e
  same : ∀ j < m+n, a.tape (s+j) = two t m f g j

theorem Shears.buffer (h : Shears a s n m t f g e) :
    Buffer a s (dualList n m e) (two t m f g) := by
  refine ⟨h.pos,dual_bound h.bound,h.fit,?_,?_,h.same⟩
  · intro j l b
    change j < m+n at l
    rw [h.same _ l,two,stitch] at b
    split at b
    next z =>
      exact (dual_mem (h.delta j (z.trans_le h.sub) (fun v => by
        rw [single_zero v] at b;exact lt_irrefl _ b))).1
    next z =>
      have x := (dual_mem (m:=m) (n:=n) (h.delta (j-m) (by omega) (fun v => by
        rw [single_zero v] at b;exact lt_irrefl _ b))).2
      rw [Nat.add_sub_of_le (le_of_not_gt z)] at x
      exact x
  intro j l
  have q := h.same 0 h.pos
  rw [Nat.add_zero] at q
  rw [h.same _ l,q,two_stamp,two_stamp]

/-! Read the large-class flag from the incrementally maintained counts. Both shear instructions require only scalar operations at the selected address. -/
abbrev Script (Y : Type) := (ℕ × ℕ) × ℕ × Ledger × Y

def readModes (n m : ℕ) (u : Mem ℕ) := flags n u (tally m u n)
def shearData (n m t : ℕ) (u : Mem ℕ) (z : Y) : Script Y :=
  ((n,m),t,book n m u,z)

def modeCell (x : Script Y) (k : ℕ) := flags x.1.1 x.2.2.1.1 x.2.2.1.2 k

def shearWord (d : Y → Held.Offset F) (x : Script Y) :=
  two x.2.1 x.1.2 (d x.2.2.2) (modeCell x)

theorem shear_eq {d : Y → Held.Offset F} {z : Y} :
    shearWord d (shearData n m t u z) = two t m (d z) (readModes n m u) := by
  change two t m (d z) (flags n u (census n m u)) = _
  rw [census_flags]
  rfl

theorem fixed_modeCell {Z : Type} {x : Z → Script Y} {i : Z → ℕ}
    (a : Fixed F x) (h : Fixed F i) : Fixed F (fun z => modeCell (x z) (i z)) := by
  have b := a.snd.snd.fst
  exact Fixed.by_test (h.lt a.fst.fst) ((Fixed.num 2).lt (b.snd.get (b.fst.get h)).fst) (.bit false)

theorem fixed_shear {d : Y → Held.Offset F}
    (g : Fixed F (fun z : Y × ℕ => d z.1 z.2)) :
    Fixed F (fun z : Script Y × ℕ => shearWord d z.1 z.2) := by
  have x := Fixed.var (F:=F) (X:=Script Y × ℕ)
  have y := x.snd.dec x.fst.fst.snd
  have z := x.fst.snd.snd.snd
  exact Fixed.by_test (x.snd.lt x.fst.fst.snd)
    (fixed_choose x.fst.snd.fst (.bit true) x.snd ((z.pair x.snd).seq g)
      (fixed_modeCell x.fst x.snd))
    (fixed_choose x.fst.snd.fst (.bit false) y ((z.pair y).seq g)
      (fixed_modeCell x.fst y))

theorem shear_emitter {d : Y → Held.Offset F}
    (g : Fixed F (fun z : Y × ℕ => d z.1 z.2))
    (h : ∀ i, Shears (A i) (S i) (N i) (M i) (D i) (d (y i))
      (readModes (N i) (M i) (U i)) (E i)) :
    Emitter A S (fun i => dualList (N i) (M i) (E i))
      (fun i => shearData (N i) (M i) (D i) (U i) (y i)) δ := by
  let K := Tick (fun i => M i+N i)
  let Z := fun j : K => (shearData (N j.1) (M j.1) (D j.1) (U j.1) (y j.1),j.2.val)
  have r : Budget (fun j : K => (A j.1).checked δ (S j.1+j.2.val)) := fun _ => checked_one ..
  exact ((fixed_shear g).paid Z r).congr fun j =>
    (congrFun shear_eq _).trans ((h j.1).same j.2.val j.2.isLt).symm

/-! The entire two-sided offset phase runs on the support list. Neither a full-size flag vector nor precomputed offsets are required. -/
theorem paid_dual {Z : Type} {z : I → Z} (v : Budget T)
    (c : Paid F z (fun i => (N i,M i)) T) (p : Paid F z E T)
    (u : ∀ i, (↑((E i).1+(E i).1):ℝ) ≤ T i) :
    Paid F z (fun i => dualList (N i) (M i) (E i)) T := by
  let B := (ℕ × ℕ) × Series
  have q := Fixed.var (F:=F) (X:=B)
  have f := q.snd.fst.inc q.snd.fst
  have a := q.fst.snd.inc q.fst.fst
  have x := Fixed.var (F:=F) (X:=B × ℕ)
  have e := x.fst.snd
  have b := Fixed.by_test (x.snd.lt e.fst) (e.snd.get x.snd)
    (x.fst.fst.snd.inc (e.snd.get (x.snd.dec e.fst)))
  have h := c.pair p
  exact (h.thenFixed a v).pair ((h.thenFixed f v).pair
    (h.seq (f.payTab (.num 0) b _ v u)))

theorem paid_shears {Z : Type} {z : I → Z} {d : Y → Held.Offset F}
    (r : 0 < δ) (v : ∀ i, (A i).Sound)
    (f : Fixed F (fun z : Y × ℕ => d z.1 z.2))
    (h : ∀ i, Shears (A i) (S i) (N i) (M i) (D i) (d (y i))
      (readModes (N i) (M i) (U i)) (E i))
    (l : ∀ i, (A i).bufferCharge δ (S i) (dualList (N i) (M i) (E i)) ≤ T i)
    (c : Paid F z (fun i => shearData (N i) (M i) (D i) (U i) (y i)) T)
    (p : Paid F z E T) (w : Paid F z (fun i => (A i).window) T)
    (g : Paid F z (fun i => (A i).desk (S i)) T) :
    Paid F z (fun i => (A i).desk (S i+(M i+N i))) T := by
  have t : Budget T := fun i => slot_one.trans (l i)
  have u (i) : (↑((E i).1+(E i).1):ℝ) ≤ T i :=
    (Nat.cast_le.mpr (Nat.le_succ _)).trans ((packet_le ..).trans (l i))
  exact paid_issue r v (fun i => (h i).buffer) l (paid_dual t c.fst p u)
    c w g (shear_emitter f h)

end

/-! Only work above the unit test is transferred to a time interval. Charging an entire empty subinterval therefore costs zero. -/
section
open Held.Online.Flex.Mass

def surplus (a : Track F) (δ : ℝ) (j : ℕ) := a.checked δ j - 1

def intervalFee (a : Track F) (δ : ℝ) (s n : ℕ) := partSum (a.surplus δ) s n

theorem surplus_nonneg : 0 ≤ a.surplus δ i := sub_nonneg.mpr (checked_one ..)

theorem interval_nonneg : 0 ≤ a.intervalFee δ s n := by
  unfold intervalFee partSum
  exact sum_nonneg fun _ _ => surplus_nonneg

theorem joined_fee (a : Track F) (δ : ℝ) (s n k : ℕ) :
    a.intervalFee δ s n + a.intervalFee δ (s+n) k = a.intervalFee δ s (n+k) := by
  unfold intervalFee partSum
  rw [sum_range_add]
  simp only [Nat.add_assoc]

theorem interval_eq (a : Track F) (δ : ℝ) (s n : ℕ) :
    a.intervalFee δ s n = partSum (a.checked δ) s n - n := by
  simp [intervalFee,partSum,surplus,sum_sub_distrib]

theorem within_offset (h : Bounded x.1 x.2) :
    a.checkedCost δ (offsets s x) ≤ ((x.2.1:ℝ)+1)+a.intervalFee δ s x.1 := by
  have v : members x.2 ⊆ Finset.range x.1 := by
    intro i e
    obtain ⟨j,b,rfl⟩ := mem_image.mp e
    exact mem_range.mpr (h j (mem_range.mp b))
  have g : (∑ i ∈ members x.2, a.surplus δ (s+i)) ≤ a.intervalFee δ s x.1 :=
    sum_le_sum_of_subset_of_nonneg v (fun _ _ _ => surplus_nonneg)
  have z : ((members x.2).card:ℝ) ≤ x.2.1 :=
    Nat.cast_le.mpr (card_image_le.trans (card_range _).le)
  rw [checkedCost,offsets,sum_image (fun _ _ _ _ e => Nat.add_left_cancel e)]
  simp only [surplus,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one] at g
  linarith only [g,z]

/-! A common upper bound for the three consecutive loops in a request or a resume. It counts list entries and the actual interval surplus. -/
theorem interval_le (h : s ≤ r) (l : r+k ≤ s+n) :
    a.intervalFee δ r k ≤ a.intervalFee δ s n := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show i+k ≤ n by omega)
  rw [hj,← joined_fee,← joined_fee]
  exact (le_add_of_nonneg_left interval_nonneg).trans (le_add_of_nonneg_right interval_nonneg)

def sliceRate (a : Track F) (δ : ℝ) (s n m k : ℕ) :=
  (↑(12*SparseKeys.depth (m+n)*(k+1):ℕ):ℝ) + a.intervalFee δ s (m+3*n)

theorem list_fee :
    (k+1:ℝ) ≤ a.sliceRate δ s n m k := by
  apply le_trans _ (le_add_of_nonneg_right interval_nonneg)
  have y : 1 ≤ 12*SparseKeys.depth (m+n) := by unfold SparseKeys.depth;omega
  exact_mod_cast le_mul_of_one_le_left (Nat.zero_le (k+1)) y

theorem slice_one : 1 ≤ a.sliceRate δ s n m k :=
  (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans list_fee

theorem Buffer.rate {q : Tape F} (h : Buffer a r x q) (l : s ≤ r)
    (p : r+x.1 ≤ s+(m+3*n)) (a₀ : x.1 ≤ m+n) (y : x.2.1 ≤ k+k) :
    a.bufferCharge δ r x ≤ a.sliceRate δ s n m k := by
  have z : (extendDeck x).2.1 + 2 ≤ 6*(k+1) := by
    change x.2.1+x.2.1+1+2 ≤ _
    omega
  have u : SparseKeys.depth x.1 ≤ SparseKeys.depth (m+n) :=
    Nat.add_le_add_right (logFactor_mono a₀) _
  have w : 2*sortCost (extendDeck x).1 (extendDeck x).2.1 ≤
      12*SparseKeys.depth (m+n)*(k+1) :=
    (Nat.mul_le_mul_left 2 (Nat.mul_le_mul u z)).trans_eq (by ring)
  have b : (↑(extendDeck x).2.1:ℝ)+1 ≤ sortCost (extendDeck x).1 (extendDeck x).2.1 := by
    exact_mod_cast (Nat.le_succ _).trans (cost_min _ _)
  have g : (2:ℝ)*sortCost (extendDeck x).1 (extendDeck x).2.1 ≤
      (↑(12*SparseKeys.depth (m+n)*(k+1):ℕ):ℝ) := by exact_mod_cast w
  have d := within_offset (a:=a) (δ:=δ) (s:=r) h.offers.small
  have i : a.intervalFee δ r (extendDeck x).1 ≤ a.intervalFee δ s (m+3*n) :=
    interval_le l p
  unfold bufferCharge slotCharge sliceRate
  linarith only [b,d,i,g]

/-! Sum the surplus on either side over any subset of stops, without a baseline proportional to the number of columns per stop. -/
theorem full_rate_sum {f z : ℕ → ℕ}
    (h : (∑ i ∈ L, partSum (a.checked δ) (f i) a.length) +
        terminal δ (fetch F) a.history 1 ≤
      ((L.card*a.length:ℕ):ℝ)+meterFee δ a.high a.cols a.window t) :
    (∑ i ∈ L, a.sliceRate δ (f i) (a.wide+1) (a.top+1) (z i)) +
        terminal δ (fetch F) a.history 1 ≤
      (↑(12*SparseKeys.depth (a.top+1+(a.wide+1))*∑ i ∈ L, (z i+1):ℕ):ℝ) +
        meterFee δ a.high a.cols a.window t := by
  have e : a.top+1+3*(a.wide+1) = a.length := rfl
  rw [mul_sum,Nat.cast_sum]
  simp only [sliceRate,interval_eq,e,sum_add_distrib,sum_sub_distrib,sum_const,
    nsmul_eq_mul] at *
  rw [Nat.cast_mul] at h
  linarith only [h]

theorem full_rates (v : Selected J a) (h : 0 ≤ δ) (u : a.high ≤ t) (g : a.Sparse t)
    (l : L ⊆ Finset.range a.stops) (z : ℕ → ℕ) :
    (∑ i ∈ L, a.sliceRate δ (a.pos i) (a.wide+1) (a.top+1) (z i)) +
      (∑ i ∈ L, a.sliceRate δ (a.middle i) (a.wide+1) (a.top+1) (z i)) +
        2*terminal δ (fetch F) a.history 1 ≤
      2*((↑(12*SparseKeys.depth (a.top+1+(a.wide+1))*∑ i ∈ L, (z i+1):ℕ):ℝ) +
        meterFee δ a.high a.cols a.window t) := by
  have r := full_rate_sum (z:=z) (f:=a.pos) (Cruise.firsts v h u g l)
  have q := full_rate_sum (z:=z) (f:=a.middle) (Cruise.seconds v h u g l)
  linarith only [r,q]

/-! A half step consists of a two-sided class transfer and a shear block. Their order is reversed on the return path. -/
section
variable {f : Held.Offset F} {g : Mem Bool} {B : I → Held.Offset F} {G : I → Mem Bool}
  {l : Series} {H : I → Series}

section

def classSlot (s m n : ℕ) (o : Bool) := if o then s else s+(m+n)
def moveSlot (s n : ℕ) (o : Bool) := if o then s+(n+n) else s

structure Passage (a : Track F) (s n m t : ℕ) (o : Bool) (p u : Mem ℕ)
    (f : Held.Offset F) (e l : Series) : Prop where
  pos : 0 < n
  width : n ≤ a.cols
  fit : s+(m+3*n) ≤ a.pos a.stops
  cr : Crossing n m p u
  delta : covered n p u e
  bound : Bounded n l
  moves : ∀ j < n, (f j).2 ≠ 0 → j ∈ members l
  cls : ∀ j < n+n, a.tape (classSlot s m n o+j) = sectionTape F t o n m p u j
  mov : ∀ j < m+n, a.tape (moveSlot s n o+j) = two t m f (readModes n m u) j

namespace Passage
variable (v : Passage a s n m t o p u f e l)
include v

theorem first : Line a (classSlot s m n o) n m t true o p u e := by
  have r := v.fit
  refine ⟨v.pos,v.width,by unfold classSlot;split <;> omega,v.cr,v.delta,?_⟩
  intro i d
  rw [v.cls i (by omega),sectionTape,stitch,ite_eq_left d]

theorem second : Line a (classSlot s m n o+n) n m t false o p u e := by
  have r := v.fit
  refine ⟨v.pos,v.width,by unfold classSlot;split <;> omega,v.cr,v.delta,?_⟩
  intro i d
  rw [Nat.add_assoc,v.cls (n+i) (by omega),sectionTape,stitch,ite_eq_right (by omega),
    Nat.add_sub_cancel_left]

theorem updates : Shears a (moveSlot s n o) n m t f (readModes n m u) l := by
  have q := v.pos
  have h := v.fit
  exact ⟨by omega,v.cr.size,by unfold moveSlot;split <;> omega,v.bound,v.moves,v.mov⟩

theorem rates :
    a.bufferCharge δ (classSlot s m n o) (suspects n p u e) ≤ a.sliceRate δ s n m (e.1+l.1) ∧
    a.bufferCharge δ (classSlot s m n o+n) (suspects n p u e) ≤ a.sliceRate δ s n m (e.1+l.1) ∧
    a.bufferCharge δ (moveSlot s n o) (dualList n m l) ≤ a.sliceRate δ s n m (e.1+l.1) := by
  refine ⟨v.first.buffer.rate ?_ ?_ ?_ ?_,v.second.buffer.rate ?_ ?_ ?_ ?_,
    v.updates.buffer.rate ?_ ?_ ?_ ?_⟩ <;>
    cases o <;> simp only [classSlot,moveSlot,suspects,dualList,ite_true,ite_false,Bool.false_eq_true] <;> omega

end Passage

end

/-! A common data record carries the two class ledgers, the two change lists and the physical state for computing offsets. -/
section
variable {Z : Type} {z : I → Z} {d : Y → Held.Offset F}

def passData (n m t : ℕ) (p u : Mem ℕ) (e l : Series) (y : Y) :=
  (((n,m),t),((e,l),book n m p,book n m u),y)

abbrev Issued (F : Type) [Field F] [DecidableEq F] (z : I → Z)
    (N M D : I → ℕ) (P U : I → Mem ℕ) (E H : I → Series) (y : I → Y) (T : I → ℝ) :=
  Paid F z (fun i => passData (N i) (M i) (D i) (P i) (U i) (E i) (H i) (y i)) T

theorem Issued.line (c : Issued F z N M D P U E H y T) (v : Budget T) (b o : Bool) :
    Paid F z (fun i => ledgerData (N i) (M i) (D i) b o (P i) (U i) (E i)) T := by
  have a := c.snd.fst.snd.fst
  have g := c.snd.fst.snd.snd
  have r := (a.fst.pair g.fst).pair (a.snd.pair g.snd)
  have s := ((Fixed.bit b).pair (.bit o)).paid (F:=F) z v
  exact c.fst.fst.pair ((c.fst.snd.pair s).pair (r.pair c.snd.fst.fst.fst))

theorem Issued.shear (c : Issued F z N M D P U E H y T) :
    Paid F z (fun i => shearData (N i) (M i) (D i) (U i) (y i)) T :=
  c.fst.fst.pair (c.fst.snd.pair (c.snd.fst.snd.snd.pair c.snd.snd))

end

end

end

end NR53.Phys.Uncut.Timeline.Track
