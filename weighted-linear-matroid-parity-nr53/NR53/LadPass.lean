import NR53.LadderLayer
import NR53.BufferedCommit
import UMP.RootVisitsTrace
import NR53.CursorTable
import NR53.Amortized

/-! Rank-two elimination on either orientation. Padding only changes
the work outside the named rectangle. The new matrix has exactly the
values prescribed by the mathematical stack. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ladder
section
open UMP.Root UMP.Root.UnitStep UMP.Root.UnitStep.Stack
variable {F R J T S : Type} [Field F] [DecidableEq F]
  {X : Type} {I : Type*} {U : I → ℝ}
variable {loc : R → ℕ} {top : J → ℕ} {xs : List R} {ys : List J}
  {m : Slab F} {A : J → R → F} {b n w r : ℕ} {now : Bool}
  {j k : J} {e f : R} {d : Device R S T X}

def small (b n w : ℕ) := max (b*b) (min n w)
def large (b n w : ℕ) := max (2*(b*b)) (max n w)
def turn (n w : ℕ) := decide (w < n)

def pivot (m : Slab F) (b w : ℕ) (low high : ℕ × ℕ) (now : Bool) : Slab F :=
  let u := if m.2.1 then (high,low) else (low,high)
  (m.1,m.2.1,Buffered.commit m.2.2 (small b m.1.1 w) (large b m.1.1 w)
    u.1.1 u.1.2 u.2.1 u.2.2 now)

omit [DecidableEq F] in
theorem pivot_count (m : Slab F) (b w : ℕ) (u v : ℕ × ℕ) (now : Bool) :
    (pivot m b w u v now).2.2.1 = if now then 0 else m.2.2.1+2 := Buffered.count .. 

omit [DecidableEq F] in
theorem cell_pivot {i j a z t h : ℕ} (hi : i < m.1.1) (hj : j < w)
    (ha : a < m.1.1) (hz : z < m.1.1) (ht : t < w) (hh : h < w)
    (dir : m.2.1 = turn m.1.1 w) :
    cell (pivot m b w (a,z) (t,h) now) i j =
      cell m i j -
        ((cell m i t * cell m z h - cell m z t * cell m i h) /
        (cell m a t * cell m z h - cell m z t * cell m a h)) * cell m a j -
        ((cell m a t * cell m i h - cell m i t * cell m a h) /
        (cell m a t * cell m z h - cell m z t * cell m a h)) * cell m z j := by
  let r := small b m.1.1 w
  let l := large b m.1.1 w
  have li : i < l := by unfold l large;omega
  have lj : j < l := by unfold l large;omega
  by_cases v : w < m.1.1
  · have d : m.2.1 = true := by simp [dir,turn,v]
    have r0 : w ≤ r := by unfold r small;omega
    simp only [pivot,cell,d,↓reduceIte]
    rw [Buffered.at_commit (hj.trans_le r0) li,
        Buffered.at_transpose _ (hj.trans_le r0) li (ht.trans_le r0) (hh.trans_le r0)]
  · have d : m.2.1 = false := by simp [dir,turn,v]
    have r0 : m.1.1 ≤ r := by unfold r small;omega
    simp only [pivot,cell,d,Bool.false_eq_true,↓reduceIte]
    rw [Buffered.at_commit (hi.trans_le r0) lj,
        Buffered.at_pivot _ (hi.trans_le r0) lj (ha.trans_le r0) (hz.trans_le r0)]

omit [DecidableEq F] in
theorem Holds.pivot [DecidableEq R] (u : Holds m xs.length loc top A)
    (l : Listing loc xs) (h : Listing top ys) (dir : m.2.1 = turn m.1.1 ys.length)
    (b : ℕ) (e f : R) (j k : J) (now : Bool) :
    Holds (Ladder.pivot m b ys.length (loc e,loc f) (top j,top k) now)
      xs.length loc top (correct xs A j k e f) := by
  refine ⟨u.size,fun i x => ?_⟩
  have lt (v : R) : loc v < m.1.1 := u.size.symm ▸ l.lt v
  rw [cell_pivot (lt i) (h.lt x) (lt e) (lt f) (h.lt j) (h.lt k) dir,correct_eq]
  simp only [u.value,eliminate2,minor2]

end

/-! An active cursor reads one masked scalar in the stored orientation.
Every step advances over one more zero or ends the search. -/
section
open Finset
open Buffered (lead lead_hit lead_bound before offset)
variable {F : Type} [Field F] {r w a b x y i j : ℕ}
variable [DecidableEq F] {I : Type*} {X : Type} {T : I → ℝ} {s : ℝ}

section

def visible (v : Slab F) (i j : ℕ) :=
  if v.1.2 i then cell v i j else 0

def ray (v : Slab F) (j i : ℕ) := visible v i j

abbrev Cursor (F : Type) := Slab F × ℕ × ℕ × ℕ

def skipping (z : Cursor F) :=
  decide (z.2.2.2 < z.2.1) && decide (visible z.1 z.2.2.2 z.2.2.1 = 0)

def skip (z : Cursor F) : Cursor F := (z.1,z.2.1,z.2.2.1,z.2.2.2+1)

def turnTime (z : Cursor F) := ((z.1.2.2.1:ℝ)+1)

omit [Field F] [DecidableEq F] in
theorem turn_budget : Budget (@turnTime F) := by intro i; simp [turnTime]

theorem skip_trace (m : Slab F) (r j a n : ℕ) (e : a+n = lead r (ray m j)) :
    Guard.Trace skipping skip (m,r,j,a) n (m,r,j,lead r (ray m j)) := by
  induction n generalizing a with
  | zero =>
    rw [Nat.add_zero] at e
    subst a
    apply Guard.Trace.halt
    by_cases u : lead r (ray m j) < r
    · have q : visible m (lead r (ray m j)) j ≠ 0 := lead_hit u
      simp [skipping,q]
    · simp [skipping,u]
  | succ n ih =>
    have b : a < lead r (ray m j) := by omega
    have l : a < r := b.trans_le (lead_bound r _)
    have q : visible m a j = 0 := before (f := ray m j) b
    exact .more (by simp [skipping,l,q]) (ih (a+1) (by omega))

theorem paid_test : Paid F (@id (Cursor F)) skipping turnTime := by
  have u := Paid.input (F := F) (a := @id (Cursor F)) (T := turnTime)
  have c := u.snd.snd
  have e := u.fst.snd.snd
  have l : ∀ i, ((id (α := Cursor F) i).1.2.2.1:ℝ) ≤ turnTime i :=
    fun _ => le_add_of_nonneg_right zero_le_one
  have v1 := Buffered.read_entry e c.fst c.snd turn_budget l
  have v2 := Buffered.read_entry e c.snd c.fst turn_budget l
  have on := (u.fst.fst.snd.pair c.snd).thenFixed (Fixed.left.get Fixed.right) turn_budget
  have val : Paid F (@id (Cursor F)) (fun i => cell i.1 i.2.2.2 i.2.2.1) turnTime :=
    Paid.choose turn_budget u.fst.snd.fst (v1.pull Subtype.val) (v2.pull Subtype.val)
  have g : Paid F (@id (Cursor F)) (fun i => visible i.1 i.2.2.2 i.2.2.1) turnTime :=
    Paid.choose turn_budget on (val.pull Subtype.val)
      ((Fixed.lit 0).paid _ (turn_budget.pull Subtype.val))
  have v := Fixed.var (F := F) (X := (ℕ × ℕ) × F)
  exact ((c.snd.pair u.snd.fst).pair g).thenFixed
    ((v.fst.fst.lt v.fst.snd).both v.snd.isZero) turn_budget

theorem paid_lead (m : I → Slab F) (r j a : I → ℕ)
    (le : ∀ i, a i ≤ lead (r i) (ray (m i) (j i))) :
    Paid F (fun i => (m i,r i,j i,a i)) (fun i => lead (r i) (ray (m i) (j i)))
      (fun i => (((lead (r i) (ray (m i) (j i))-a i:ℕ):ℝ)+1)*((m i).2.2.1+1:ℝ)) := by
  let v := fun i => lead (r i) (ray (m i) (j i))
  let z : I → Cursor F := fun i => (m i,r i,j i,a i)
  have w := Fixed.var (F := F) (X := Cursor F)
  have g : Paid F id skip turnTime := (w.fst.pair (w.snd.fst.pair
    (w.snd.snd.fst.pair (w.snd.snd.snd.inc (.num 1))))).paid id turn_budget
  have c := Guard.trace_paid (b := @skip F) turn_budget (fun _ => rfl) (paid_test (F := F)) g
    z (fun i => (m i,r i,j i,v i)) (fun i => v i - a i) r
    (fun i => skip_trace _ _ _ _ _ (Nat.add_sub_of_le (le i)))
    (fun i => (Nat.sub_le _ _).trans (lead_bound _ _))
  exact (Paid.input.pair Paid.input.snd.fst).seq c.snd.snd.snd

end

/-! Refresh a whole layer of active flags. The extra fee equals the
number of cursor positions advanced times the cost of a scalar read. -/
section

def heads (m : Slab F) (r p : ℕ) : Mem ℕ :=
  tab 0 p fun j => lead r (ray m j)

def Ahead (m : Slab F) (r p : ℕ) (c : Mem ℕ) :=
  ∀ j < p, c j ≤ lead r (ray m j)

def gapCost (m : Slab F) (r p : ℕ) (c : Mem ℕ) :=
  ((p:ℝ)+1+offset p (heads m r p)-offset p c)*((m.2.2.1:ℝ)+1)

variable {m : Slab F} {c : Mem ℕ} {p : ℕ}

theorem heads_eq (m : Slab F) (r : ℕ) (v : j < p) :
    heads m r p j = lead r (ray m j) := by simp [heads,v]

theorem Ahead.le (v : Ahead m r p c) :
    offset p c ≤ offset p (heads m r p) := by
  apply sum_le_sum
  intro j e
  rw [heads_eq _ _ (mem_range.mp e)]
  exact Nat.cast_le.mpr (v _ (mem_range.mp e))

theorem offset_bound (m : Slab F) (r p : ℕ) :
    offset p (heads m r p) ≤ (p:ℝ)*r := by
  calc
    _ ≤ ∑ _ ∈ range p, (r:ℝ) := by
      apply sum_le_sum
      intro j e
      rw [heads_eq _ _ (mem_range.mp e)]
      exact Nat.cast_le.mpr (lead_bound _ _)
    _ = _ := by simp

theorem Ahead.budget (v : Ahead m r p c) : 1 ≤ gapCost m r p c := by
  have := v.le
  exact one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α := ℝ) p]) (by simp)

theorem paid_heads (m : I → Slab F) (r p : I → ℕ) (c : I → Mem ℕ)
    (v : ∀ i, Ahead (m i) (r i) (p i) (c i)) :
    Paid F (fun i => (m i,r i,p i,c i)) (fun i => heads (m i) (r i) (p i))
      (fun i => gapCost (m i) (r i) (p i) (c i)) := by
  let a := fun i => (m i,r i,p i,c i)
  let f := fun i j => lead (r i) (ray (m i) j)
  let s := fun i k => tab 0 k (f i)
  let U := fun i j => (((f i j-c i j:ℕ):ℝ)+1)*((m i).2.2.1+1:ℝ)
  have h : Budget (fun i => gapCost (m i) (r i) (p i) (c i)) := fun i => (v i).budget
  have u (i j) : 1 ≤ U i j := one_le_mul_of_one_le_of_one_le (by simp) (by simp)
  apply Paid.amortized (s := s) (n := p) (U := U) h (fun i j _ => u i j) 1 _
    Paid.input.snd.snd.fst
  · exact ((Fixed.num 0).empty.paid a h).congr (by intro; funext; simp [s])
  · let b := fun t : Tick p => ((a t.1,t.2.val),s t.1 t.2.val)
    let V := fun t : Tick p => U t.1 t.2.val
    have z := Paid.input (F := F) (a := b) (T := V)
    have hv : Budget V := fun _ => u _ _
    have x := z.fst.fst
    have i := z.fst.snd
    have l := (x.snd.snd.snd.pair i).thenFixed (Fixed.left.get Fixed.right) hv
    have q := (x.fst.pair (x.snd.fst.pair (i.pair l))).seq
      (paid_lead _ _ _ _ (fun t => v t.1 _ t.2.isLt))
    have w := Fixed.var (F := F) (X := Mem ℕ × ℕ × ℕ)
    exact ((z.snd.pair (i.pair q)).thenFixed (w.fst.put w.snd.fst w.snd.snd) hv).congr
      (fun t => tab_succ 0 (f t.1) t.2.val)
  · intro i
    unfold U
    rw [← sum_mul,Nat.cast_one,one_mul,gapCost]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have e : (∑ j ∈ range (p i), (((f i j - c i j : ℕ):ℝ)+1)) =
        ∑ j ∈ range (p i), (((heads (m i) (r i) (p i) j:ℝ)-c i j)+1) := by
      apply sum_congr rfl
      intro j hj
      rw [heads_eq _ _ (mem_range.mp hj),Nat.cast_sub (v i j (mem_range.mp hj))]
    rw [e,sum_add_distrib,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
    unfold offset
    linarith

end

end

/-! Positions before the scalar cursor are exactly a gap in the
abstract list. The order proof therefore makes stored cursors reusable. -/
section
open UMP.Root UMP.Root.UnitStep UMP.Root.UnitStep.Stack
variable {F R J T S : Type} [Field F] [DecidableEq F]
  {X : Type} {I : Type*} {U : I → ℝ}

section
variable {loc : R → ℕ} {top : J → ℕ} {xs : List R} {ys : List J}
  {m : Slab F} {A : J → R → F} {b n w r : ℕ} {now : Bool}
  {j k : J} {e f : R} {d : Device R S T X}
open UMP.Root.Cursor
open Buffered (lead le_lead lead_bound lead_hit lead_lt)

theorem gap_iff (l : Listing loc xs) {z : R → F} {g : Mem F}
    (v : ∀ i, g (loc i) = z i) (a : ℕ) (u : a ≤ xs.length) :
    a ≤ lead xs.length g ↔ Gap xs (xs.drop a) z := by
  constructor
  · intro h
    refine ⟨xs.take a,(List.take_append_drop _ _).symm,?_⟩
    intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_take_iff_getElem.mp hi
    rw [← v,l.addr]
    exact (le_lead _ _ _ |>.mp h).2 j (lt_min_iff.mp hj).1
  · rintro ⟨front,he,h⟩
    have eq : front = xs.take a :=
      List.append_cancel_right (he.symm.trans (List.take_append_drop a xs).symm)
    subst front
    refine (le_lead _ _ _).mpr ⟨u,fun i hi => ?_⟩
    have lt := hi.trans_le u
    have e := h xs[i] (List.mem_take_iff_getElem.mpr ⟨i,lt_min hi lt,rfl⟩)
    simpa only [← v,l.addr i lt] using e

omit [DecidableEq F] in
theorem Holds.mask {a : R → Bool} (h : Holds m n loc top A) (t : Live m loc a)
    (j : J) (i : R) : ray m (top j) (loc i) = masked a (A j) i := by
  simp only [ray,visible,t i,h.value,masked]

def alive (m : Slab F) (w : ℕ) := tab false w
  fun i => decide (heads m m.1.1 w i < m.1.1)

theorem Holds.active [Fintype R] [DecidableEq R] {q : Engine R S T}
    (h : Holds m xs.length loc top A) (l : Listing loc xs)
    (u : Listing top ys) (t : Live m loc q.active) (j : J) :
    alive m ys.length (top j) = (q.step xs A).active j := by
  simp only [alive,tab_in _ _ (u.lt j),heads_eq _ _ (u.lt j),h.size,Engine.step,cache_eq]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  have v := h.mask t j
  constructor
  · intro e
    let i := lead xs.length (ray m (top j))
    have ne := lead_hit e
    have nz' : nz (masked q.active (A j)) xs[i] = true := by
      rw [nz,decide_eq_true_eq,← v,l.addr]
      exact ne
    cases eq : xs.find? (nz (masked q.active (A j))) with
    | none => exact False.elim ((List.find?_eq_none.mp eq _ (l.covers _)) nz')
    | some => rfl
  · intro e
    obtain ⟨i,hi⟩ := Option.isSome_iff_exists.mp e
    obtain ⟨non,_⟩ := List.find?_eq_some_iff_getElem.mp hi
    refine lead_lt (l.lt i) ?_
    rw [v];exact of_decide_eq_true non

theorem ahead [Fintype R] [DecidableEq R] {x : X} {p : Path R T}
    {m' : Slab F} {c : Mem ℕ} (l : Listing loc xs) (u : Listing top ys)
    (h : Holds m xs.length loc top A) (t : Live m loc (d.snap x).active)
    (safe : CursorSafe d xs (A,x) j k p)
    (old : c = heads m m.1.1 ys.length)
    (new : Holds m' xs.length loc top (correct xs A j k p.1.1 p.1.2))
    (on : Live m' loc (d.snap (d.commit x p.1.1 p.1.2 p.2)).active) :
    Ahead m' m'.1.1 ys.length c := by
  intro i hi
  subst c
  let v := ys[i]
  have e : top v = i := u.addr _ hi
  rw [heads_eq _ _ hi,← e,h.size,new.size]
  let a := lead xs.length (ray m (top v))
  have le : a ≤ xs.length := lead_bound _ _
  apply (gap_iff l (new.mask on v) a le).mpr
  exact safe v _ ((gap_iff l (h.mask t v) a le).mp le_rfl)

end

/-! A pass over the numerical layers. The same loop loads initial
active flags or commits a successful path. Its state keeps both the
matrix handles and the cursor table for each layer. -/
section
variable {k i b t n w : ℕ} {s : ℝ}

section

abbrev Rack (F : Type) := Shelf F × Marks
abbrev Command := (ℕ × Bool × Bool) × Picks
abbrev Job (F : Type) := Command × Rack F
abbrev Edit (F : Type) := ((ℕ × Bool × Bool) × (ℕ × ℕ) × (ℕ × ℕ)) ×
  (Slab F × ℕ) × Mem ℕ

def remask (m : Slab F) (alive : Mem Bool) : Slab F :=
  ((m.1.1,alive),m.2)

def off (a : Mem Bool) (p : ℕ × ℕ) := store (store a p.1 false) p.2 false

def origin (x : Job F) : Rack F :=
  let v := x.2.1 0
  let mask := if x.1.1.2.1 then off v.1.2 (x.1.2 0) else (fun _ => true)
  (store x.2.1 0 (remask v mask),x.2.2)

def editing (x : Job F) (k : ℕ) (y : Rack F) : Edit F :=
  ((x.1.1,x.1.2 k,x.1.2 (k+1)),(remask (x.2.1 k) (y.1 k).1.2,(x.2.1 (k+1)).1.1),x.2.2 k)

def alter (z : Edit F) : Slab F :=
  if z.1.1.2.1 then pivot z.2.1.1 z.1.1.1 z.2.1.2 z.1.2.1 z.1.2.2 z.1.1.2.2
  else z.2.1.1

def tabs (z : Edit F) := heads (alter z) (alter z).1.1 z.2.1.2

def bits (n w : ℕ) (h : Mem ℕ) := tab false w fun i => decide (h i < n)

def applyEdit (z : Edit F) :=
  (alter z,tabs z,bits (alter z).1.1 z.2.1.2 (tabs z))

def write (k : ℕ) (y : Rack F) (high : Slab F)
    (u : Slab F × Mem ℕ × Mem Bool) : Rack F :=
  (store (store y.1 k u.1) (k+1) (remask high u.2.2),store y.2 k u.2.1)

def change (x : Job F) (k : ℕ) (y : Rack F) : Rack F :=
  write k y (x.2.1 (k+1)) (applyEdit (editing x k y))

def pass (x : Job F) := scan (origin x) (change x)
abbrev event (x : Job F) (i : ℕ) := editing x i (pass x i)

structure Can (z : Edit F) : Prop where
  pos : 0 < z.1.1.1
  small : z.2.1.1.2.2.1+2 ≤ 2*z.1.1.1
  ordered : Ahead (alter z) (alter z).1.1 z.2.1.2 z.2.2

def Valid (x : Job F) (k : ℕ) := ∀ i < k, Can (event x i)

variable {x : Job F} {y : Rack F} {z : Edit F}

omit [DecidableEq F] in
theorem alter_info (z : Edit F) : (alter z).1 = z.2.1.1.1 ∧
    (alter z).2.1 = z.2.1.1.2.1 := by unfold alter;split <;> exact ⟨rfl,rfl⟩

theorem Can.limit (h : Can z) : (alter z).2.2.1 ≤ 2*z.1.1.1 := by
  have le := h.small
  unfold alter
  split
  · rw [pivot_count];split <;> omega
  · omega

theorem change_old (h : i < k) :
    (change x k y).1 i = y.1 i ∧ (change x k y).2 i = y.2 i := by
  simp [change,write,store_other _ _ h.ne,store_other _ _ (show i ≠ k+1 by omega)]

theorem change_at :
    (change x k y).1 k = alter (editing x k y) ∧
    (change x k y).2 k = tabs (editing x k y) := by
  simp [change,write,applyEdit,store_other _ _ (show k ≠ k+1 by omega)]

theorem change_last :
    (change x k y).1 (k+1) =
     remask (x.2.1 (k+1)) (alive (alter (editing x k y)) (x.2.1 (k+1)).1.1) := by
  simp only [change,write,store_same,applyEdit]
  rfl

theorem same_size (x : Job F) (k i : ℕ) :
    ((pass x k).1 i).1.1 = (x.2.1 i).1.1 := by
  induction k with
  | zero => simp [pass,scan,origin,remask,store];split <;> simp_all
  | succ k ih =>
    change ((change x k (pass x k)).1 i).1.1 = _
    by_cases e : i = k
    · subst i; rw [change_at.1,(alter_info _).1];rfl
    by_cases g : i = k+1
    · subst i; rw [change_last];rfl
    rw [change,write]
    simp only [store_other _ _ e,store_other _ _ g,ih]

theorem Valid.succ (h : Valid x k) (u : Can (event x k)) : Valid x (k+1) := by
  intro i hi
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h'|rfl
  · exact h i h'
  · exact u

end

/-! Cost for one layer. The change in total cursor position is
nonnegative. Only a flush pays for the padded rectangular product. -/
section
open Buffered (offset)
variable {z : Edit F} {x : Job F} {a : I → X}

def productCharge (s : ℝ) (b n w : ℕ) (now : Bool) : ℝ :=
  if now then wideTime s (small b n w) (large b n w) else 0

def spend (s : ℝ) (b n w : ℕ) (now : Bool) (init next : Mem ℕ) : ℝ :=
  ((large b n w:ℝ)+1 + (offset w next - offset w init)) * (2*b+1:ℝ)
    + productCharge s b n w now

def price (s : ℝ) (z : Edit F) : ℝ :=
  spend s z.1.1.1 z.2.1.1.1.1 z.2.1.2 z.1.1.2.2 z.2.2 (tabs z)

theorem productCharge_nonneg (s : ℝ) (b n w : ℕ) (now : Bool) :
    0 ≤ productCharge s b n w now := by
  unfold productCharge wideTime;split <;> positivity

theorem Can.basic (h : Can z) :
    ((large z.1.1.1 z.2.1.1.1.1 z.2.1.2:ℝ)+1)*(2*z.1.1.1+1:ℝ) ≤ price s z := by
  have a := h.ordered.le
  unfold price spend tabs
  exact le_add_of_le_of_nonneg
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sub_nonneg.mpr a)) (by positivity))
    (productCharge_nonneg ..)

theorem Can.budget (h : Can z) : 1 ≤ price s z :=
  le_trans (one_le_mul_of_one_le_of_one_le (by simp) (by simp)) h.basic

theorem Can.columns (h : Can z) : (z.2.1.2:ℝ) ≤ price s z := by
  have u : (z.2.1.2:ℝ) ≤ large z.1.1.1 z.2.1.1.1.1 z.2.1.2 := by
    exact_mod_cast (show z.2.1.2 ≤ large z.1.1.1 z.2.1.1.1.1 z.2.1.2 by unfold large;omega)
  exact (u.trans (by nlinarith)).trans h.basic

theorem Can.cursor_fee (h : Can z) :
    gapCost (alter z) (alter z).1.1 z.2.1.2 z.2.2 ≤ price s z := by
  have v : (z.2.1.2:ℝ) ≤ large z.1.1.1 z.2.1.1.1.1 z.2.1.2 := by
    exact_mod_cast (show z.2.1.2 ≤ large z.1.1.1 z.2.1.1.1.1 z.2.1.2 by unfold large;omega)
  have w : ((alter z).2.2.1:ℝ) ≤ 2*z.1.1.1 := by exact_mod_cast h.limit
  have l := h.ordered.le
  unfold price spend gapCost tabs
  apply le_add_of_le_of_nonneg _ (productCharge_nonneg ..)
  exact mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)

theorem Can.product (h : Can z) (now : z.1.1.2.2 = true) :
    wideTime s (Ladder.small z.1.1.1 z.2.1.1.1.1 z.2.1.2) (large z.1.1.1 z.2.1.1.1.1 z.2.1.2)
      ≤ price s z := by
  unfold price spend productCharge tabs
  rw [now,ite_eq_left rfl]
  exact le_add_of_nonneg_left
    (mul_nonneg (add_nonneg (by positivity) (sub_nonneg.mpr h.ordered.le)) (by positivity))

theorem room (n w : ℕ) (hb : 0 < b) :
    0 < small b n w ∧ small b n w ≤ large b n w ∧ 2*b ≤ large b n w ∧
    2*(b:ℝ) ≤ 2 * Real.sqrt (small b n w) := by
  have le : b ≤ b*b := by nlinarith
  have u : (b:ℝ) ≤ Real.sqrt (small b n w) := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    exact_mod_cast (show b^2 ≤ small b n w by rw [sq];exact le_max_left _ _)
  exact ⟨by unfold small;omega,by unfold large small;omega,by unfold large;omega,by linarith⟩

/-! The per-layer fee covers both orientations and the unpivoted first
pass. Direction, padding and conditional flushing use scalar tests. -/
theorem fixed_max {j l : X → ℕ} (u : Fixed F j) (v : Fixed F l) :
    Fixed F (fun i => max (j i) (l i)) :=
  ((u.lt v).by_test v u).congr fun _ => by split <;> omega

theorem fixed_min {j l : X → ℕ} (u : Fixed F j) (v : Fixed F l) :
    Fixed F (fun i => min (j i) (l i)) :=
  ((u.lt v).by_test u v).congr fun _ => by split <;> omega

theorem fixed_dims {j n w : X → ℕ} (u : Fixed F j) (v : Fixed F n) (t : Fixed F w) :
    Fixed F (fun i => (small (j i) (n i) (w i),large (j i) (n i) (w i))) :=
  (fixed_max (u.times u) (fixed_min v t)).pair
    (fixed_max ((Fixed.num 2).times (u.times u)) (fixed_max v t))

theorem paid_pivot (P : ProductSpec F s Thin) (hs : 2 ≤ s) (q : I → Edit F)
    (h : ∀ i, Can (q i)) :
    Paid F q (fun i => pivot (q i).2.1.1 (q i).1.1.1 (q i).2.1.2
      (q i).1.2.1 (q i).1.2.2 (q i).1.1.2.2) (fun i => price s (q i)) := by
  let m := fun i => (q i).2.1.1
  let n := fun i => (m i).1.1
  let w := fun i => (q i).2.1.2
  let b := fun i => (q i).1.1.1
  let U := fun i => price s (q i)
  let r := fun i => small (b i) (n i) (w i)
  let l := fun i => large (b i) (n i) (w i)
  have u : Budget U := fun i => (h i).budget
  have a := Fixed.var (F := F) (X := Edit F)
  have mat := a.snd.fst.fst
  have ab := a.fst.snd
  have uv := mat.snd.fst.branch (ab.snd.pair ab.fst) ab
  have dims := fixed_dims a.fst.fst.fst mat.fst.fst a.snd.fst.snd
  have arg := ((mat.snd.snd.pair (dims.pair uv)).pair a.fst.fst.snd.snd).paid q u
  have sp (i : I) := room (n i) (w i) (h i).pos
  have cap (i : I) : (m i).2.2.1 + 2 ≤ 2*b i := (h i).small
  have room' (i : I) : ((m i).2.2.1:ℝ)+2 ≤ 2*(b i:ℝ) := by exact_mod_cast cap i
  have v := arg.seq (Buffered.paid_commit P hs (fun i => (m i).2.2) r l _ _ _ _ _ u
    (fun i => (sp i).1) (fun i => (sp i).2.1)
    (fun i => (cap i).trans (sp i).2.2.1) (fun i => (room' i).trans (sp i).2.2.2)
    (fun i => le_trans (mul_le_mul (le_add_of_nonneg_right zero_le_one) (by linarith [room' i]) (by positivity)
      (by positivity)) (h i).basic)
    (fun i e => (h i).product e))
  exact (mat.fst.paid q u).pair ((mat.snd.fst.paid q u).pair v)

theorem paid_edit (P : ProductSpec F s Thin) (hs : 2 ≤ s) (q : I → Edit F)
    (h : ∀ i, Can (q i)) :
    Paid F q (fun i => applyEdit (q i)) (fun i => price s (q i)) := by
  let V := fun i => price s (q i)
  have u : Budget V := fun i => (h i).budget
  have a := Paid.input (F := F) (a := q) (T := V)
  have m : Paid F q (fun i => alter (q i)) V :=
    Paid.choose u a.fst.fst.snd.fst ((paid_pivot P hs q h).pull Subtype.val)
      (a.snd.fst.fst.pull Subtype.val)
  have col := a.snd.fst.snd
  have p := m.pair (m.fst.fst.pair (col.pair a.snd.snd))
  have t := p.seq ((paid_heads _ _ _ _ (fun i => (h i).ordered)).mono
    (fun i => (h i).cursor_fee))
  have g := Fixed.var (F := F) (X := (ℕ × ℕ × Mem ℕ) × ℕ)
  have z := m.fst.fst.pair (col.pair t)
  have v := z.seq (Fixed.right.fst.payTab (Fixed.bit false)
    ((g.fst.snd.snd.get g.snd).lt g.fst.fst) _ u (fun i => (h i).columns))
  exact m.pair (t.pair v)

end

end

end

end NR53.Ladder
