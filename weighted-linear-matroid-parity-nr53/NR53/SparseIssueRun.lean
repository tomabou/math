import NR53.SparseDeckPicked
import NR53.NeedleBill
import NR53.DeltaTablesSilent

/-! The numeric addresses in each chunk are local. Consecutive selected positions need no explicit gap walk. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Phys.Uncut.Timeline.Track
open Finset
variable {L : Finset ℕ} {s r t j i k : ℕ}
variable {F : Type} [Field F] [DecidableEq F] {a : Track F} {δ : ℝ}
  {I : Type*} {A : I → Track F} {S R : I → ℕ} {V : I → Finset ℕ} {J : Issuer F}

section
open Held.Online.Sweep
open SparseKeys
variable {x : Packet} {X : I → Packet} {Q : I → Tape F}

def offsets (s : ℕ) (x : Packet) :=
  (members x.2).image fun j => s+j

theorem offset_count (s : ℕ) (x : Packet) :
    (offsets s x).card = (members x.2).card :=
  card_image_of_injective _ (fun _ _ e => Nat.add_left_cancel e)

theorem offset_hit (s : ℕ) (x : Packet) (j : ℕ) :
    s+j ∈ offsets s x ↔ j ∈ members x.2 := by simp [offsets]

theorem offset_point (s : ℕ) (x : Packet) (t u : ℕ) (l : j < (members x.2).card) :
    pointAt (offsets s x) t j = s+pointAt (members x.2) u j := by
  let f := fun i : Fin (offsets s x).card => s+pointAt (members x.2) u i.val
  have b (i : Fin (offsets s x).card) := i.isLt.trans_eq (offset_count s x)
  have d : StrictMono f := fun i k e => Nat.add_lt_add_left (point_strict u e (b k)) s
  have g := orderEmbOfFin_unique (s:=offsets s x) rfl
    (fun i => (offset_hit s x _).mpr (point_mem u (b i))) d
  have r := l.trans_eq (offset_count s x).symm
  rw [pointAt,dite_eq_left r]
  exact (congrFun g ⟨j,r⟩).symm

structure Offers (a : Track F) (s : ℕ) (x : Packet) (q : Tape F) : Prop where
  small : Bounded x.1 x.2
  fits : s+x.1 ≤ a.pos a.stops
  keep : ∀ j < x.1, s+j ∈ a.required → j ∈ members x.2
  get : ∀ j ∈ members x.2, a.tape (s+j) = q j

theorem Offers.covers {q : Tape F} (h : Offers a s x q) :
    Covers a s (s+x.1) (offsets s x) := by
  refine ⟨Nat.le_add_right ..,h.fits,?_,?_⟩
  · intro i e
    obtain ⟨j,v,rfl⟩ := mem_image.mp e
    obtain ⟨k,u,rfl⟩ := mem_image.mp v
    exact mem_Ico.mpr ⟨Nat.le_add_right ..,Nat.add_lt_add_left (h.small _ (mem_range.mp u)) _⟩
  intro j l r w
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le l
  exact (offset_hit s x i).mpr (h.keep i (by omega) w)

/-! An executable sparse board update. It accepts unordered candidate offsets, and never receives a sorted subsequence or a set as input. -/

def slotCharge (a : Track F) (δ : ℝ) (s : ℕ) (x : Packet) :=
  (sortCost x.1 x.2.1:ℝ) + a.checkedCost δ (offsets s x)

theorem slot_one : 1 ≤ a.slotCharge δ s x :=
  (checkedCost_one (a:=a) (δ:=δ) (L:=offsets s x)).trans (le_add_of_nonneg_left (by positivity))

/-! A batch starts with a clock read. A clock change inside a constant-time run requires a preceding bulk operation. -/
section
open Held.Online.Flex Held.Online.Flex.Mass
open Held.Online (time tag)

structure Buffer (a : Track F) (s : ℕ) (x : Packet) (q : Tape F) : Prop where
  pos : 0 < x.1
  small : Bounded x.1 x.2
  fits : s+x.1 ≤ a.pos a.stops
  active : ∀ j < x.1, tag (a.tape (s+j)) < 4 → j ∈ members x.2
  timed : ∀ j < x.1, time (a.tape (s+j)) = time (a.tape s)
  commands : ∀ j < x.1, a.tape (s+j) = q j

theorem tick_fixed (a : Track F) (j : ℕ) (g : tag (a.tape j) ≠ 0)
    (f : time (a.tape j) = time (a.tape (j+1))) :
    a.tickAt (j+1) = a.tickAt (j+1+1) := by
  rw [tick_next,tick_next]
  change (min (time (a.tape j)) (bulks a.tape j)-1)/a.window =
    (min (time (a.tape (j+1))) (bulks a.tape (j+1))-1)/a.window
  rw [count_next,afterCount,ite_eq_right g,f]
  rfl

theorem Buffer.trigger {q : Tape F} (h : Buffer a s x q) (b : j+1 < x.1)
    (g : s+(j+1) ∈ a.required) : j+1 ∈ members x.2 ∨ j ∈ members x.2 := by
  rcases mem_union.mp g with k|k
  · exact Or.inl (h.active _ b (mem_filter.mp k).2)
  right
  have u : j < x.1 := by omega
  have l := (mem_filter.mp k).2
  rw [← add_assoc] at l
  have t := (h.timed j u).trans (h.timed _ b).symm
  rw [← add_assoc] at t
  exact h.active _ u (by
    by_contra! e
    exact l (tick_fixed a (s+j) (by omega) t))

end

/-! Compute the first position and the successor of every candidate, allowing repetitions and clipping the final successor. -/
def addEdge (x : Packet) (k : ℕ) :=
  if k < x.2.1 then x.2.2 k else
  if k < x.2.1+x.2.1 then
    if x.2.2 (k-x.2.1)+1 < x.1 then x.2.2 (k-x.2.1)+1 else 0
  else 0

def extendDeck (x : Packet) : Packet :=
  (x.1,x.2.1+x.2.1+1,tab 0 (x.2.1+x.2.1+1) (addEdge x))

theorem bounded_edges (p : 0 < x.1) (e : Bounded x.1 x.2) :
    Bounded x.1 (extendDeck x).2 := by
  intro i l
  change i < x.2.1+x.2.1+1 at l
  change tab 0 _ _ i < _
  rw [tab_in _ _ l,addEdge]
  split
  next g => exact e _ g
  split_ifs <;> assumption

theorem first_edge (x : Packet) : 0 ∈ members (extendDeck x).2 := by
  let n := x.2.1+x.2.1
  have h := Nat.lt_succ_self n
  refine mem_image.mpr ⟨n,mem_range.mpr h,?_⟩
  change tab 0 (n+1) (addEdge x) n = _
  rw [tab_in _ _ h,addEdge]
  unfold n
  split_ifs <;> omega

theorem add_edges (v : j ∈ members x.2) :
    j ∈ members (extendDeck x).2 ∧ (j+1 < x.1 → j+1 ∈ members (extendDeck x).2) := by
  obtain ⟨i,l,rfl⟩ := mem_image.mp v
  have e := mem_range.mp l
  let n := x.2.1+x.2.1+1
  have a : i < n := by unfold n;omega
  have b : x.2.1+i < n := by unfold n;omega
  constructor
  · refine mem_image.mpr ⟨i,mem_range.mpr a,?_⟩
    change tab 0 n (addEdge x) i = _
    rw [tab_in _ _ a,addEdge,ite_eq_left e]
  intro w
  refine mem_image.mpr ⟨_,mem_range.mpr b,?_⟩
  change tab 0 n (addEdge x) _ = _
  rw [tab_in _ _ b,addEdge,ite_eq_right (by omega),ite_eq_left (by omega),
    Nat.add_sub_cancel_left,ite_eq_left w]

theorem Buffer.offers {q : Tape F} (h : Buffer a s x q) :
    Offers a s (extendDeck x) q := by
  have b := bounded_edges h.pos h.small
  refine ⟨b,h.fits,?_,?_⟩
  · intro i l e
    cases i with
    | zero => exact first_edge _
    | succ j =>
      exact (h.trigger l e).elim (fun z => (add_edges z).1) (fun z => (add_edges z).2 l)
  intro i u
  obtain ⟨k,t,rfl⟩ := mem_image.mp u
  exact h.commands _ (b _ (mem_range.mp t))

/-! The sparse board driver constructs all frontiers. It pays for candidate duplication, sorting, access, and the actual online update. -/
theorem extend_paid (X : I → Packet) {T : I → ℝ} (b : Budget T)
    (h : ∀ i, (sortCost (extendDeck (X i)).1 (extendDeck (X i)).2.1:ℝ) ≤ T i) :
    Paid F X (fun i => extendDeck (X i)) T := by
  have g := Fixed.var (F:=F) (X:=Packet)
  have n := (g.snd.fst.inc g.snd.fst).inc (.num 1)
  have f := Fixed.var (F:=F) (X:=Packet × ℕ)
  have d := f.fst.snd.fst
  have v := (f.fst.snd.snd.get (f.snd.dec d)).inc (.num 1)
  have p : Fixed F (fun i : Packet × ℕ => addEdge i.1 i.2) :=
    Fixed.by_test (f.snd.lt d) (f.fst.snd.snd.get f.snd) (Fixed.by_test
      (f.snd.lt (d.inc d)) (Fixed.by_test (v.lt f.fst.fst) v (.num 0)) (.num 0))
  have r (i) : (↑((X i).2.1+(X i).2.1+1:ℕ):ℝ) ≤ T i :=
    (Nat.cast_le.mpr ((Nat.le_add_right _ 2).trans (cost_min _ _))).trans (h i)
  exact (g.fst.paid X b).pair ((n.paid X b).pair (n.payTab (.num 0) p X b r))

def bufferCharge (a : Track F) (δ : ℝ) (s : ℕ) (x : Packet) :=
  slotCharge a δ s (extendDeck x)

/-! Multiple chunks are billed against a single execution of the matrix maintenance algorithm. -/

end

/-! A real bulk slot already pays for reading an entire row or column. Its mask may therefore be generated at the selected index. -/
section
open Held.Online Held.Online.Sweep Held.Online.Flex
open SparseKeys
variable {x : Packet} {X : I → Packet} {Q : I → Tape F}
open Alarm.Pilot (fetch message)
open Windows.Pending (span)
variable {Y : Type} {y : I → Y} {T : I → ℝ} {m n w : ℕ} {o b : Bool}

theorem bulk_checked (l : j < a.pos a.stops) (d : tag (a.tape j) = 0) :
    (a.cols:ℝ) ≤ a.checked δ j := by
  have z : j ∈ a.required :=
    mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr l,by rw [d];decide⟩)
  rw [checked,ite_eq_left z,cell,price,message]
  apply le_trans _ (le_add_of_nonneg_left (Nat.cast_nonneg _))
  apply le_trans _ (fee_cost ..)
  apply le_trans _ (Windows.Pending.debit_fee ..)
  rw [live_dim]
  have e : Windows.Pending.bulk (marker (a.history.2.1 j)) = true :=
    decide_eq_true d
  exact (Windows.Pending.big_debit _ _ _ false e).2

theorem alloc_check {C : Charts} (l : j < a.pos a.stops) (h : w ≤ a.cols)
    (d : a.tape j = action F t b o w C r) :
    (allocation w o C r:ℝ) ≤ a.checked δ j := by
  rw [alloc_eq (F:=F) (t:=t) (b:=b),← d]
  split
  next z => exact (Nat.cast_le.mpr h).trans (bulk_checked l z)
  rw [Nat.cast_zero]
  exact zero_le_one.trans (checked_one ..)

/-! An emitter generates one command from its data and a single address. Its cost must follow from the same scalar program returning that command. -/
abbrev Emitter (A : I → Track F) (S : I → ℕ) (X : I → Packet) (y : I → Y) (δ : ℝ) :=
  Paid F (fun j : Tick (fun i => (X i).1) => (y j.1,j.2.val))
    (fun j => (A j.1).tape (S j.1+j.2.val))
    (fun j => (A j.1).checked δ (S j.1+j.2.val))

def indexAt (s : ℕ) (x : Packet) (j : ℕ) := pointAt (offsets s x) (s+x.1) j

theorem Offers.equation {q : Tape F} (h : Offers a s x q)
    (b : j < (offsets s x).card) :
    indexAt s x j = s+(normalize x).2 j := by
  rw [offset_count] at b
  rw [indexAt,offset_point s x _ 0 b,(normalize_spec x h.small).2 _ b 0]

theorem Offers.index {q : Tape F} (h : Offers a s x q)
    (b : j < (offsets s x).card) :
    (normalize x).2 j < x.1 := by
  have w := (h.covers.at_index b).2
  change indexAt s x j < s+x.1 at w
  rw [h.equation b] at w
  omega

theorem Emitter.select (e : Emitter A S X y δ) (h : ∀ i, Offers (A i) (S i) (X i) (Q i)) :
    Paid F (fun j : Tick (fun i => (offsets (S i) (X i)).card) =>
      (y j.1,(normalize (X j.1)).2 j.2.val))
      (fun j => (A j.1).tape (indexAt (S j.1) (X j.1) j.2.val))
      (fun j => (A j.1).checked δ (indexAt (S j.1) (X j.1) j.2.val)) := by
  let K := Tick (fun i => (offsets (S i) (X i)).card)
  let z := fun j : K => S j.1+(normalize (X j.1)).2 j.2.val
  have t : (fun j : K => indexAt (S j.1) (X j.1) j.2.val) = z :=
    funext fun j => (h j.1).equation j.2.isLt
  have p := e.pull (fun j : K => ⟨j.1,⟨_,(h j.1).index j.2.isLt⟩⟩)
  have f (j : K) := congrFun t j
  simp only [f]
  exact p

/-! The sparse board loop generates its next command only at the next sorted slot. No input tape or dense mask array is assumed. -/
abbrev Cache (F Y : Type) := (Series × Y) × ℕ × Desk F

def cacheAt (a : Track F) (s : ℕ) (x : Packet) (z : Y) : Cache F Y :=
  ((normalize x,z),a.window,a.desk s)

theorem stream_loop (d : 0 < δ) (v : ∀ i, (A i).Sound)
    (h : ∀ i, Offers (A i) (S i) (X i) (Q i)) (e : Emitter A S X y δ) :
    Paid F (fun i => (A i).cacheAt (S i) (X i) (y i))
      (fun i => (A i).desk (S i+(X i).1))
      (fun i => (A i).checkedCost δ (offsets (S i) (X i))) := by
  let V := fun i => offsets (S i) (X i)
  let T := fun i => (A i).checkedCost δ (V i)
  let m := fun i => (V i).card
  let P := fun i => indexAt (S i) (X i)
  let w := fun i j => (A i).checked δ (P i j)
  let D := fun i => (A i).cacheAt (S i) (X i) (y i)
  have g : Paid F D (fun i => (A i).desk (P i (m i))) T := by
    have r (i) : ∑ j ∈ Finset.range (m i), w i j ≤ (↑(1:ℕ):ℝ)*T i := by
      rw [Nat.cast_one,one_mul]
      exact (point_sum (V i) (S i+(X i).1) ((A i).checked δ)).le.trans
        (le_add_of_nonneg_left zero_le_one)
    have u := Paid.input (F:=F) (a:=D) (T:=T)
    have c : Paid F D m T := u.fst.fst.fst.congr fun i =>
      (normalize_spec _ (h i).small).1.trans (offset_count _ _).symm
    have z : Paid F D (fun i => (A i).desk (P i 0)) T :=
      u.snd.snd.congr fun i => (h i).covers.before_first
    apply Paid.amortized (n:=m) (s:=fun i j => (A i).desk (P i j)) (U:=w)
      (fun _ => checkedCost_one) (fun _ _ _ => checked_one ..) 1 r c z
    let K := Tick m
    let Z := fun i : K => ((D i.1,i.2.val),(A i.1).desk (P i.1 i.2.val))
    have p := Fixed.var (F:=F) (X:=(Cache F Y × ℕ) × Desk F)
    have a : Budget (fun i : K => w i.1 i.2.val) := fun _ => checked_one ..
    have f := p.fst.fst.fst.snd.pair (p.fst.fst.fst.fst.snd.get p.fst.snd)
    have q := (f.paid Z a).seq (e.select h)
    have l (i : K) : P i.1 i.2.val < (A i.1).pos (A i.1).stops :=
      ((h i.1).covers.at_index i.2.isLt).2.trans_le (h i.1).fits
    have b := ((p.fst.fst.snd.fst.paid Z a).pair q).pair (p.snd.paid Z a)
    exact b.seq ((check_one d (fun i : K => v i.1) l).congr (fun i =>
      (h i.1).covers.between i.2.isLt))
  exact g.congr fun i => congrArg (A i).desk (point_last _ _)

/-! The same budget pays for expanding the key list, sorting it, executing the generated commands and maintaining the board. -/
theorem packet_le (a : Track F) (δ : ℝ) (s : ℕ) (x : Packet) :
    (↑(x.2.1+1):ℝ) ≤ a.bufferCharge δ s x := by
  apply le_trans _ (le_add_of_nonneg_right (zero_le_one.trans checkedCost_one))
  refine Nat.cast_le.mpr (le_trans ?_ (cost_min (extendDeck x).1 (extendDeck x).2.1))
  change x.2.1+1 ≤ x.2.1+x.2.1+1+2
  omega

theorem paid_issue {Z : Type} {z : I → Z} (d : 0 < δ) (v : ∀ i, (A i).Sound)
    (h : ∀ i, Buffer (A i) (S i) (X i) (Q i))
    (b : ∀ i, (A i).bufferCharge δ (S i) (X i) ≤ T i)
    (p : Paid F z X T) (c : Paid F z y T)
    (w : Paid F z (fun i => (A i).window) T)
    (g : Paid F z (fun i => (A i).desk (S i)) T)
    (e : Emitter A S X y δ) :
    Paid F z (fun i => (A i).desk (S i+(X i).1)) T := by
  let D := fun i => extendDeck (X i)
  have t : Budget T := fun i => slot_one.trans (b i)
  have r (i) : (sortCost (D i).1 (D i).2.1:ℝ) ≤ T i :=
    (le_add_of_nonneg_right (zero_le_one.trans checkedCost_one)).trans (b i)
  have n := (p.seq (extend_paid X t r)).seq (paid_normalize D r)
  have f := stream_loop d v (X:=D) (fun i => (h i).offers) e
  exact ((n.pair c).pair (w.pair g)).seq (f.mono (fun i =>
    (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans (b i)))

end

end NR53.Phys.Uncut.Timeline.Track
