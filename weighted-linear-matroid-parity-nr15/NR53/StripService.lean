import NR53.SeatsCount
import NR53.NestedBook
import NR53.NestedProgram
import NR53.SeatsCost
import NR53.FixedLogic

/-! Chain of branch masks. Test axes get odd keys. A selected real axis gets the even key of the first branch containing it. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Nested
open Finset

section

abbrev Strip := (ℕ × Ids) × Mem (Mem Bool) × Mem Bool

namespace Strip
variable {w : Strip} {r t i j : ℕ}

abbrev width (w : Strip) := w.1.1
abbrev len (w : Strip) := w.1.2.1
abbrev slot (w : Strip) := w.1.2.2
abbrev size (w : Strip) := w.width+2*w.len
abbrev head (w : Strip) (r : ℕ) := w.width+r
abbrev foot (w : Strip) (r : ℕ) := w.width+w.len+r
def hit (w : Strip) (i r : ℕ) := w.2.2 i && w.2.1 (w.slot r) i
def landing (w : Strip) (i : ℕ) := scan w.len (fun r q =>
  if w.hit i r then (if r < q then r else q) else q)
def key (w : Strip) (i : ℕ) :=
  if i < w.width then 2 * w.landing i w.len
  else if i < w.width + w.len then 2*(i-w.width)+1
  else 2*(i-(w.width+w.len))+1

def keys (w : Strip) := tab 0 w.size w.key
def order (w : Strip) := Seats.arrange w.size (2*w.len) w.keys
abbrev d (w : Strip) := w.order.1
abbrev address (w : Strip) := Seats.places w.keys w.size (2*w.len)
def read (w : Strip) (k : ℕ) := w.order.2.2 k - 1
abbrev loc (w : Strip) (r : ℕ) := w.address (w.head r)

def Ascends (w : Strip) :=
  ∀ i < w.width, ∀ r t, r ≤ t → t < w.len → w.hit i r → w.hit i t

theorem reached (a : r < w.len) (i j : ℕ) :
    w.landing i j ≤ r ↔ ∃ t < j, t ≤ r ∧ w.hit i t := by
  induction j with
  | zero => simp [landing,scan,Nat.not_le.mpr a]
  | succ j ih =>
    change (if w.hit i j then (if j < w.landing i j then j else w.landing i j)
      else w.landing i j) ≤ r ↔ _
    rw [Nat.exists_lt_succ_right,← ih]
    by_cases e : w.hit i j = true
    · rw [ite_eq_left e,and_iff_left e]
      split <;> omega
    · simp [e]

theorem landing_le (w : Strip) (i j : ℕ) : w.landing i j ≤ w.len := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    change (if w.hit i j then (if j < w.landing i j then j else w.landing i j)
      else w.landing i j) ≤ _
    split_ifs <;> omega

theorem Ascends.first (h : w.Ascends) (b : i < w.width) (a : r < w.len) :
    w.landing i w.len ≤ r ↔ w.hit i r := by
  rw [reached a]
  exact ⟨by rintro ⟨t,_,e,y⟩;exact h i b t r e a y,fun e => ⟨r,a,le_rfl,e⟩⟩

theorem real_key (h : i < w.width) : w.keys i = 2*w.landing i w.len := by
  rw [keys,tab_in _ _ (show i < w.size by unfold size; omega),key,ite_eq_left h]

theorem head_lt (w : Strip) (a : r < w.len) : w.head r < w.size := by unfold head size;omega
theorem foot_lt (w : Strip) (a : r < w.len) : w.foot r < w.size := by unfold foot size;omega

theorem head_key (a : r < w.len) : w.keys (w.head r) = 2*r+1 := by
  rw [keys,tab_in _ _ (w.head_lt a),key,head]
  split_ifs <;> omega

theorem foot_key (a : r < w.len) : w.keys (w.foot r) = 2*r+1 := by
  rw [keys,tab_in _ _ (w.foot_lt a),key,foot]
  split_ifs <;> omega

theorem split_index (b : i < w.size) :
    i < w.width ∨ (∃ r < w.len, i = w.head r) ∨ ∃ r < w.len, i = w.foot r := by
  unfold size at b
  by_cases e : i < w.width
  · exact .inl e
  by_cases g : i < w.width+w.len
  · exact .inr (.inl ⟨i-w.width,by omega,by unfold head;omega⟩)
  · exact .inr (.inr ⟨i-(w.width+w.len),by omega,by unfold foot;omega⟩)

theorem bound (w : Strip) : ∀ i < w.size, w.keys i ≤ 2*w.len := by
  intro i b
  rcases split_index b with h|⟨r,a,rfl⟩|⟨r,a,rfl⟩
  · rw [real_key h]
    exact Nat.mul_le_mul_left _ (landing_le _ _ _)
  · rw [head_key a];omega
  · rw [foot_key a];omega

end Strip

end

/-! An odd-key slot directly precedes its mate. Its predecessors are exactly the selected real axes and the earlier auxiliary pairs. -/
namespace Strip
variable {w : Strip} {r t i j : ℕ}

theorem width_le (w : Strip) : w.width ≤ w.size := Nat.le_add_right _ _

theorem same_key (a : r < w.len) (b : i < w.size) :
    w.keys i = 2*r+1 ↔ i = w.head r ∨ i = w.foot r := by
  rcases split_index b with u|⟨t,c,rfl⟩|⟨t,c,rfl⟩
  · rw [real_key u]
    unfold head foot;omega
  · rw [head_key c]
    unfold head foot;omega
  · rw [foot_key c]
    unfold head foot;omega

theorem loc_at (a : r < w.len) : w.loc r = Seats.low w.keys w.size (2*r+1) := by
  have b := w.head_lt a
  rw [loc,address,Seats.placed b (w.bound _ b),head_key a]
  have h : (range (w.head r)).filter (fun i => w.keys i = 2*r+1) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro i g
    obtain ⟨c,d⟩ := mem_filter.mp g
    have u := mem_range.mp c
    have v := (same_key a (u.trans b)).mp d
    unfold head foot at *
    omega
  rw [Seats.freq,h,card_empty,Nat.add_zero]

theorem follows (a : r < w.len) : w.address (w.foot r) = w.loc r + 1 := by
  have b := w.foot_lt a
  rw [address,Seats.placed b (w.bound _ b),foot_key a,loc_at a]
  have h : (range (w.foot r)).filter (fun i => w.keys i = 2*r+1) = {w.head r} := by
    ext i
    simp only [mem_filter,mem_range,mem_singleton]
    constructor
    · rintro ⟨c,e⟩
      exact ((same_key a (c.trans b)).mp e).resolve_right c.ne
    · rintro rfl
      exact ⟨by unfold head foot;omega,head_key a⟩
  rw [Seats.freq,h,card_singleton]

theorem read_at (a : i < w.size) : w.read (w.address i) = i := by
  rw [read,order,address,Seats.inverse w.bound a,Nat.add_sub_cancel]

theorem loc_lt (a : r < w.len) : w.loc r < w.d := by
  rw [d,order,Seats.before,loc,address,Seats.before_iff w.bound (w.head_lt a),head_key a]
  omega

theorem previous (a : r < w.len) (b : t < r) : w.loc t+1 < w.loc r := by
  rw [← follows (b.trans a)]
  apply Seats.key_lt w.bound (w.foot_lt (b.trans a)) (w.head_lt a)
  rw [foot_key (b.trans a),head_key a]
  omega

theorem real_at (h : w.Ascends) (a : r < w.len) (b : i < w.width) :
    w.address i < w.loc r ↔ w.hit i r := by
  rw [loc_at a,address,Seats.before_iff w.bound (b.trans_le w.width_le),real_key b,← h.first b a]
  omega

theorem real_before (h : w.Ascends) (a : r < w.len) (b : i < w.width) :
    w.address i < w.loc r+1 ↔ w.hit i r := by
  have e : w.address i ≠ w.loc r := fun v =>
    (show i ≠ w.head r by unfold head;omega)
      (Seats.unique w.bound (b.trans_le w.width_le) (w.head_lt a) v)
  rw [← real_at h a b]
  omega

theorem small (w : Strip) : w.d ≤ w.size := by
  rw [d,order,Seats.before,Seats.low]
  exact (card_filter_le _ _).trans_eq (card_range _)

/-! Identify the sites of each bordered principal block with the appropriate prefix of the sorted order. -/
section
open Skew Wedge Wedge.Spin
variable {F I : Type} [Field F] [DecidableEq I] {X : List I}
  {e : I ≃ Fin w.width}

section

structure At (w : Strip) (e : I ≃ Fin w.width) (r : ℕ) (X : List I) : Prop where
  grow : w.Ascends
  valid : r < w.len
  selected : ∀ i, i ∈ X ↔ w.hit (e i).val r

def label (e : I ≃ Fin w.width) (X : List I) (r : ℕ) : Sites X (Fin r) → ℕ
  | .inl none => w.head r
  | .inl (some v) => (e v.val).val
  | .inr (.inl v) => w.head v.val
  | .inr (.inr v) => w.foot v.val

namespace At
variable (c : At w e r X)
include c

omit [DecidableEq I] in
theorem valid_label (i : Sites X (Fin r)) : label e X r i < w.size := by
  rcases i with (_|i)|(i|i)
  · exact w.head_lt c.valid
  · exact (e i.val).isLt.trans_le w.width_le
  · exact w.head_lt (i.isLt.trans c.valid)
  · exact w.foot_lt (i.isLt.trans c.valid)

omit [DecidableEq I] in
theorem inj : Function.Injective (label e X r) := by
  have p := c.valid
  rintro ((_ | a) | (b | d)) ((_ | i) | (j | k)) h <;>
    simp only [label,head,foot,Fin.val_inj,Equiv.apply_eq_iff_eq] at h <;>
    first | rfl | (congr 2;first | exact Subtype.ext h | exact Fin.ext (by omega)) | omega

omit [DecidableEq I] in
theorem early (i : Sites X (Fin r)) : w.address (label e X r i) < w.loc r + 1 := by
  rcases i with (_|i)|(i|i)
  · exact Nat.lt_succ_self _
  · exact (real_before c.grow c.valid (e i.val).isLt).mpr ((c.selected _).mp i.property)
  · have h := previous c.valid i.isLt
    exact (lt_trans (Nat.lt_succ_self _) h).trans (Nat.lt_succ_self _)
  · rw [label,follows (i.isLt.trans c.valid)]
    exact (previous c.valid i.isLt).trans (Nat.lt_succ_self _)

omit [DecidableEq I] in
theorem covered (b : i < w.size) (a : w.address i < w.loc r+1) :
    ∃ u, label e X r u = i := by
  rcases split_index b with h|⟨t,u,rfl⟩|⟨t,u,rfl⟩
  · let y := e.symm ⟨i,h⟩
    have z : (e y).val = i := by simp [y]
    have v : y ∈ X := (c.selected y).mpr (z.symm ▸ (real_before c.grow c.valid h).mp a)
    exact ⟨.inl (some ⟨y,v⟩),z⟩
  · rcases lt_trichotomy t r with h|h|h
    · exact ⟨.inr (.inl ⟨t,h⟩),rfl⟩
    · exact ⟨.inl none,by rw [h];rfl⟩
    · exact (a.not_ge (Nat.le_of_lt (previous u h))).elim
  · by_cases v : t < r
    · exact ⟨.inr (.inr ⟨t,v⟩),rfl⟩
    · rw [follows u] at a
      rcases Nat.eq_or_lt_of_le (le_of_not_gt v) with e|e
      · subst t;omega
      · have := previous u e
        omega

def put (c : At w e r X) (i : Sites X (Fin r)) : Fin (w.loc r+1) :=
  ⟨w.address (label e X r i),c.early i⟩

omit [DecidableEq I] in
theorem bij : Function.Bijective c.put := by
  constructor
  · intro i j h
    exact c.inj (Seats.unique w.bound (c.valid_label i) (c.valid_label j) (congrArg Fin.val h))
  · intro v
    have m := (loc_lt c.valid).trans_le w.small
    obtain ⟨k,t,h⟩ := Seats.cover w.bound (v.isLt.trans_le (Nat.succ_le_of_lt m))
    obtain ⟨i,g⟩ := c.covered t (by rw [address,h];exact v.isLt)
    refine ⟨i,Fin.ext ?_⟩
    change w.address (label e X r i) = _
    rw [g];exact h

def sites (c : At w e r X) := Equiv.ofBijective c.put c.bij
end At

end

/-! Construct the concrete augmented table using the two sorted address maps. The contact and signal data are arrays of row handles. -/
section
variable {A : Form F (I → F)} {j₀ : I} {C G : Grid F}

def kind (w : Strip) (i : ℕ) :=
  if i < w.width then 0 else if i < w.width+w.len then 1 else 2

def book (w : Strip) (C G : Grid F) : Book F :=
  ((w.d,w.size),
    (tab 2 w.size (fun k => w.kind (w.read k)),
      tab 0 w.size w.read,w.address),
    tab (fun _ => 0) w.size (fun k => C (w.read k)),
    tab (fun _ => 0) w.size (fun k => G (w.slot (w.read k-w.width))))

def ref (w : Strip) (e : I ≃ Fin w.width) (i : I) :=
  Fin.castLE w.width_le (e i)

theorem tag_at (b : i < w.size) :
    (w.book C G).tag (w.address i) = w.kind i := by
  simp only [book,Book.tag]
  rw [tab_in _ _ (Seats.bounded w.bound b),read_at b]

theorem label_at (b : i < w.size) :
    (w.book C G).label (w.address i) = i := by
  simp only [book,Book.label]
  rw [tab_in _ _ (Seats.bounded w.bound b),read_at b]

theorem contact_at (b : i < w.size) :
    (w.book C G).contact (w.address i) = C i := by
  simp only [book,Book.contact]
  rw [tab_in _ _ (Seats.bounded w.bound b),read_at b]

theorem column_at (a : r < w.len) :
    (w.book C G).column (w.loc r) = G (w.slot r) := by
  simp only [book,Book.column]
  rw [tab_in _ _ (Seats.bounded w.bound (w.head_lt a)),read_at (w.head_lt a),
    head,Nat.add_sub_cancel_left]

theorem At.chain {f : Module.Dual F (I → F)} (c : At w e r X)
    (b : ∀ i ∈ X, ∀ j, C (e i).val (e j).val = physical A i j)
    (u : ∀ i, G (w.slot r) (e i).val = f (axis F i)) :
    Chain (w.book C G) A X f (w.ref e) c.sites := by
  refine ⟨loc_lt c.valid,rfl,?_,?_,?_,fun _ => rfl,?_,?_,?_,?_,?_,?_⟩
  · rw [loc,tag_at (w.head_lt c.valid),kind,head]
    have := c.valid
    split_ifs <;> omega
  · intro i
    change (w.book C G).tag (w.address (e i.val).val) = 0
    rw [tag_at ((e i.val).isLt.trans_le w.width_le),kind,ite_eq_left (e i.val).isLt]
  · intro i
    exact label_at ((e i.val).isLt.trans_le w.width_le)
  · intro i h
    apply le_of_not_gt
    intro g
    exact h ((c.selected i).mpr ((real_before c.grow c.valid (e i).isLt).mp g))
  · intro j
    change (w.book C G).tag (w.address (w.head j.val)) = 1
    rw [tag_at (w.head_lt (j.isLt.trans c.valid)),kind,head]
    have := c.valid
    split_ifs <;> omega
  · intro j
    change (w.book C G).tag (w.address (w.foot j.val)) = 2
    rw [tag_at (w.foot_lt (j.isLt.trans c.valid)),kind,foot]
    split_ifs <;> omega
  · exact fun j => (follows (j.isLt.trans c.valid)).symm
  · intro i j
    change (w.book C G).contact (w.address (e i.val).val) (e j).val = _
    rw [contact_at ((e i.val).isLt.trans_le w.width_le),b _ i.property]
  · intro i
    rw [column_at c.valid]
    exact u i

end

end

/-! Searching a chain costs at most one mask scan per axis. Stable counting sort is charged separately. -/
section
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ} {x : ι → Strip}

theorem twice {X : Type} {a : X → ℕ} (h : Fixed F a) :
    Fixed F (fun x => 2*a x) := (h.inc h).congr (fun _ => (two_mul _).symm)

theorem fixed_size : Fixed F size := by
  have a := Fixed.var (X:=Strip) (F:=F)
  exact a.fst.fst.inc (twice a.fst.snd.fst)

theorem paid_key (x : ι → Strip × ℕ) :
    Paid F x (fun i => (x i).1.key (x i).2) (fun i => ((x i).1.len:ℝ)+1) := by
  let T := fun i => ((x i).1.len:ℝ)+1
  have b : Budget T := fun _ => by simp [T]
  have a := Fixed.var (X:=Strip × ℕ) (F:=F)
  have p := Fixed.var (X:=((Strip × ℕ) × ℕ) × ℕ) (F:=F)
  have u := p.fst.fst.fst
  have g := (u.snd.snd.get p.fst.fst.snd).both
    ((u.snd.fst.get (u.fst.snd.snd.get p.fst.snd)).get p.fst.fst.snd)
  have t := a.fst.fst.snd.fst.payScan a.fst.fst.snd.fst
    (g.branch (Fixed.by_test (p.fst.snd.lt p.snd) p.fst.snd p.snd) p.snd) x b
    (fun i => le_add_of_nonneg_right zero_le_one)
  have y := Fixed.var (X:=(Strip × ℕ) × ℕ) (F:=F)
  have m := y.fst.fst.fst.fst
  have n := m.inc y.fst.fst.fst.snd.fst
  exact ((a.paid x b).pair t).thenFixed (Fixed.by_test (y.fst.snd.lt m) (twice y.snd)
    (Fixed.by_test (y.fst.snd.lt n) ((twice (y.fst.snd.dec m)).inc (.num 1))
      ((twice (y.fst.snd.dec n)).inc (.num 1)))) b

def load (w : Strip) : ℝ := ((w.size:ℝ)+1)*(w.len+1)

theorem load_ge (w : Strip) : (w.size:ℝ)+1 ≤ w.load :=
  le_mul_of_one_le_right (by positivity) (by simp)

theorem enough (x : ι → Strip) : Budget (fun i => (x i).load) :=
  fun _ => (le_add_of_nonneg_left (by positivity)).trans (load_ge _)

theorem paid_keys (x : ι → Strip) :
    Paid F x (fun i => (x i).keys) (fun i => (x i).load) := by
  have b := enough x
  exact Paid.tabulate (n:=fun i => (x i).size) (f:=fun i => (x i).key)
    (U:=fun i => ((x i).len:ℝ)+1) b (fun _ => by simp) 1
    (by intro i; simp only [Nat.cast_one,one_mul,load];gcongr;linarith)
    (fixed_size.paid x b) ((Fixed.num 0).paid x b) (paid_key _)

theorem paid_order (x : ι → Strip) :
    Paid F x (fun i => (x i).order) (fun i => (x i).load) := by
  have b := enough x
  have a := Fixed.var (X:=Strip) (F:=F)
  refine (((fixed_size.pair (twice a.fst.snd.fst)).paid x b).pair (paid_keys x)).seq
    (Seats.paid _ b (fun i => ?_) (fun i => ?_))
  · exact (le_add_of_nonneg_right zero_le_one).trans (load_ge _)
  · refine le_trans ?_ (load_ge (x i))
    change ((2*(x i).len+1:ℕ):ℝ) ≤ _
    unfold size
    exact_mod_cast (by omega : 2*(x i).len+1 ≤ (x i).width+2*(x i).len+1)

/-! Bind the row handles and test columns to the permuted slots with a constant number of scans. -/
abbrev Request (F : Type) := Strip × Grid F × Grid F
abbrev Table (F : Type) := Request F × Seats.Layout

theorem paid_book (z : ι → Request F) :
    Paid F z (fun i => (z i).1.book (z i).2.1 (z i).2.2)
      (fun i => (z i).1.load) := by
  let x := fun i => (z i).1
  have b := enough x
  have u : ∀ i, ((x i).size:ℝ) ≤ (x i).load :=
    fun i => (le_add_of_nonneg_right zero_le_one).trans (load_ge _)
  have v := Paid.input (F:=F) (a:=z) (T:=fun i => (x i).load)
  have d := v.pair (v.fst.seq (paid_order x))
  let q := fun i => (z i,(x i).order)
  have a := Fixed.var (F:=F) (X:=Table F)
  have n := a.fst.fst.seq fixed_size
  have r := Fixed.var (F:=F) (X:=Table F × ℕ)
  have e := (r.fst.snd.snd.snd.get r.snd).dec (.num 1)
  have w := r.fst.fst.fst.fst.fst
  have g := r.fst.fst.fst.fst.snd
  have y := Fixed.by_test (e.lt w) (.num 0)
    (Fixed.by_test (e.lt (w.inc g.fst)) (.num 1) (.num 2))
  have t := n.payTab (.num 2) y q b u
  have j := n.payTab (.num 0) e q b u
  have c := n.payTab (Fixed.lit 0).empty (r.fst.fst.snd.fst.get e) q b u
  have l := n.payTab (Fixed.lit 0).empty (r.fst.fst.snd.snd.get (g.snd.get (e.dec w))) q b u
  exact d.seq (((a.snd.fst.pair n).paid q b).pair
    ((t.pair (j.pair (a.snd.snd.fst.paid q b))).pair (c.pair l)))

end

/-! The sorted table returns a response at every selected test. No nonzero-kernel evidence is passed as data. -/
section
open Matrix Skew Wedge Wedge.Spin
variable {F I : Type} [Field F] [DecidableEq I] {X : List I}
  {e : I ≃ Fin w.width}
variable {A : Form F (I → F)} {j₀ : I} {C G : Grid F}
variable [DecidableEq F]

def serve (w : Strip) (C G : Grid F) : Grid F :=
  tab (fun _ => 0) w.len (fun r => (w.book C G).result (w.loc r))

theorem At.hit_at [Fintype I] {f : Module.Dual F (I → F)} (c : At w e r X)
    (b : ∀ i ∈ X, ∀ j, C (e i).val (e j).val = physical A i j)
    (u : ∀ i, G (w.slot r) (e i).val = f (axis F i))
    {y : Option (Chosen X) → F} (v : oddMatrix A X f *ᵥ y = 0) (a : y ≠ 0) :
    ∃ z, oddMatrix A X f *ᵥ z = 0 ∧ z ≠ 0 ∧
      ∀ i, w.serve C G r (e i).val = raised A X f z i := by
  have h := c.chain b u
  have l := restrict (Chain.couplings (w.book C G) (w.ref e) c.sites) c.sites h.encoded
    v a h.len (w.book C G).kernels (Elim.Priced.Leading.correct _ _)
  refine ⟨Chain.vector (w.book C G) c.sites,l.1,l.2,fun i => ?_⟩
  rw [serve,tab_in _ _ c.valid]
  exact h.lifted i

end

/-! A costed chain lookup table. A single nonempty chain is charged only for its own size and its actual number of live sites. -/
section
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ} {x : ι → Strip}

def fee (s : ℝ) (w : Strip) := w.load + WideChoice.tariff s w.d w.size

theorem full {s : ℝ} (w : Strip) : w.load ≤ w.fee s :=
  le_add_of_nonneg_right (WideChoice.nonneg ..)

theorem enough_fee (s : ℝ) (w : Strip) : 1 ≤ w.fee s :=
  (show (1:ℝ) ≤ (w.size:ℝ)+1 from le_add_of_nonneg_left (by positivity)).trans (w.load_ge.trans w.full)

theorem paid_serve {s : ℝ} (P : ProductSpec F s (fun n b => b ≤ n)) (hs : 2 < s)
    (z : ι → Request F) (u : ∀ i, 0 < (z i).1.len) :
    Paid F z (fun i => (z i).1.serve (z i).2.1 (z i).2.2)
      (fun i => (z i).1.fee s) := by
  let x := fun i => (z i).1
  let y := fun i => (z i).1.book (z i).2.1 (z i).2.2
  let T := fun i => (x i).fee s
  have b : Budget T := fun _ => enough_fee _ _
  have l : ∀ i, (x i).load ≤ T i := fun _ => full _
  have m : ∀ i, Book.cost s (y i) ≤ T i :=
    fun _ => le_add_of_nonneg_left (zero_le_one.trans (enough x _))
  have a := Paid.input (F:=F) (a:=z) (T:=T)
  have y₀ := ((paid_book z).mono l).seq ((Book.paid P hs y
    (fun i => (Nat.zero_le _).trans_lt (loc_lt (u i))) (fun _ => small _)).mono m)
  have r := Fixed.var (F:=F) (X:=(Strip × Seats.Layout) × Grid F)
  have v := Fixed.var (F:=F) (X:=((Strip × Seats.Layout) × Grid F) × ℕ)
  have n := r.fst.fst.fst.snd.fst
  have q := v.fst.fst.snd.snd.fst.get (v.fst.fst.fst.fst.fst.inc v.snd)
  refine ((a.fst.pair (a.fst.seq ((paid_order x).mono l))).pair y₀).seq
    (n.payTab (Fixed.lit 0).empty (v.fst.snd.get q) _ b (fun i => ?_))
  refine le_trans ?_ ((x i).load_ge.trans (l i))
  change ((x i).len:ℝ) ≤ _
  unfold size
  exact_mod_cast (by omega : (x i).len ≤ (x i).width+2*(x i).len+1)

end

end Strip

end NR53.Nested
