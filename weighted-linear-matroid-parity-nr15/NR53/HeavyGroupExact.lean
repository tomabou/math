import NR53.HeavyCounts
import NR53.HeavyPlan

/-! A consecutive block of nested masks. One histogram determines every size used by the stable partitions. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Heavy.Group
open Finset Nested

section
variable {n m i j k l t : ℕ} {X : Grid Bool} {s : State}
  {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ}

abbrev Block := (ℕ × ℕ) × (ℕ × ℕ) × Mem ℕ

namespace Block
variable (x : Block)
abbrev width := x.1.1
abbrev count := x.1.2
abbrev lo := x.2.1.1
abbrev hi := x.2.1.2
abbrev enter := x.2.2
def first (i : ℕ) := max x.lo (x.enter i)
def hist := (Seats.starts (Seats.counts x.enter x.width).1 (x.count+2)).2
def mass (k : ℕ) := x.hist (k+1)
def standard (k : ℕ) := decide (x.mass k < 2*x.hist k)
def individual (g : Mem ℕ) (i : ℕ) := decide (x.mass (x.first i) < 2*g i)
end Block

structure Chain (x : Block) (X : Grid Bool) : Prop where
  order : x.lo ≤ x.hi
  bound : x.hi ≤ x.count
  face : ∀ k, x.lo ≤ k → k < x.hi → ∀ i < x.width, X k i = true ↔ x.enter i ≤ k

theorem size_low (f : Mem ℕ) (p : Mem Bool) (h : ∀ i < n, p i = true ↔ f i ≤ k) :
    size n p = Seats.low f n (k+1) := by
  induction n with
  | zero => simp [size,enumerate,scan,Seats.low]
  | succ n ih =>
    have t := ih fun i u => h i (by omega)
    have q := h n (Nat.lt_succ_self _)
    unfold Seats.low at t ⊢
    rw [range_add_one,filter_insert]
    change (if p n then pushId n (enumerate p n) else enumerate p n).1 = _
    by_cases b : p n = true
    · have e := Nat.lt_succ_of_le (q.mp b)
      rw [ite_eq_left e,card_insert_of_notMem (by simp),ite_eq_left b]
      exact congrArg Nat.succ t
    rw [ite_eq_right b,ite_eq_right (show ¬ f n < k+1 from fun l => b (q.mpr (Nat.le_of_lt_succ l)))]
    exact t

variable {x : Block}
namespace Chain
variable (c : Chain x X) (h : x.lo ≤ k) (v : k < x.hi)
include c h v

theorem mass : x.mass k = size x.width (X k) := by
  unfold Block.mass Block.hist
  rw [Seats.prefix_at (by have := c.bound; omega : k+1 < x.count+2)]
  exact (size_low _ _ (c.face k h v)).symm

theorem entered (p : i < x.width) : X k i = true ↔ x.first i ≤ k := by
  rw [c.face k h v i p,Block.first,max_le_iff]
  simp [h]
end Chain

end

/-! Stable rank refinement. One bounded index per axis represents the last step where its membership differed from a common reference bit. -/
section
variable {n m i j k l h a b t p q : ℕ} {X : Grid Bool} {s : State}
  {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ}

def Before (u i v j : ℕ) := u < v ∨ u = v ∧ i < j

def switch (m k : ℕ) (z y : Bool) (p : ℕ) :=
  if y then (if z then p else m+(k+1)) else (if z then m-(k+1) else p)

def Range (m k p : ℕ) : Prop := m ≤ p+k ∧ p ≤ m+k

theorem range_start (m k : ℕ) : Range m k m := by unfold Range; omega

theorem next_range {z y : Bool} (g : Range m k p) :
    Range m (k+1) (switch m k z y p) := by
  unfold Range at *
  unfold switch
  split_ifs <;> omega

theorem bound_index (g : Range m k p) (e : k ≤ m) : p ≤ 2*m := by
  have := g.2
  omega

theorem unchanged {z y : Bool} (c : z = y) : switch m k z y p = p := by
  subst y;cases z <;> rfl

theorem compare {z y v : Bool} (a : Range m k p) (b : Range m k q) (c : k < m)
    (d : y = v → p = q ∨ y = z)
    (r : Before (switch m k z y p) i (switch m k z v q) j) :
    (y = v ∧ Before p i q j) ∨ (y = false ∧ v = true) := by
  unfold Range at *
  cases z <;> cases y <;> cases v <;> simp [switch,Before] at * <;> omega

/-! Only the first appearance of an axis needs an individual test. After that its decisions equal the common bit of the interval. -/
section
variable {B : Mem Bool} {Y : Bool} {e : ℕ}

def ribbon (m a : ℕ) (B : Mem Bool) :=
  scan m fun k p => if k < a then p else switch m k (B k) false p

def key (m a : ℕ) (B : Mem Bool) (e : ℕ) (Y : Bool) (k : ℕ) :=
  if e < k then switch m e (B e) Y (ribbon m a B e)
  else ribbon m a B k

def choice (B : Mem Bool) (e : ℕ) (Y : Bool) (k : ℕ) :=
  if k < e then false else if k = e then Y else B k

theorem ribbon_range (m a : ℕ) (B : Mem Bool) (k : ℕ) : Range m k (ribbon m a B k) := by
  induction k with
  | zero => exact range_start _ _
  | succ k ih =>
    rw [ribbon,scan]
    split
    · change Range m (k+1) (ribbon m a B k)
      unfold Range at *;omega
    exact next_range ih

theorem key_range (m a : ℕ) (B : Mem Bool) (e : ℕ) (Y : Bool) (k : ℕ) :
    Range m k (key m a B e Y k) := by
  rw [key]
  split
  · have v := next_range (z:=B e) (y:=Y) (ribbon_range m a B e)
    unfold Range at *;omega
  exact ribbon_range ..

theorem next_key (h : a ≤ k) :
    key m a B e Y (k+1) = switch m k (B k) (choice B e Y k) (key m a B e Y k) := by
  rcases lt_trichotomy k e with p|rfl|p
  · rw [key,ite_eq_right (by omega : ¬ e < k+1),key,ite_eq_right (by omega : ¬ e < k),
      choice,ite_eq_left p,ribbon,scan,ite_eq_right (not_lt_of_ge h)]
  · simp [key,choice]
  simp [key,choice,p,p.ne',not_lt_of_ge p.le,p.trans (Nat.lt_succ_self k)]
  exact (unchanged rfl).symm

theorem share {f : ℕ} {V : Bool}
    (h : choice B e Y k = choice B f V k) :
    key m a B e Y k = key m a B f V k ∨ choice B e Y k = B k := by
  by_cases c : e < k
  · right;rw [choice,ite_eq_right (by omega),ite_eq_right (by omega)]
  by_cases b : f < k
  · right; rw [h,choice,ite_eq_right (by omega),ite_eq_right (by omega)]
  left
  rw [key,ite_eq_right c,key,ite_eq_right b]

end

end

/-! Simultaneous description of the size and rank bits used in the original postorder loop. -/
section
variable {n m i j k l t : ℕ} {X : Grid Bool} {s : State}
  {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ}

section
variable {x : Block}

section

def Block.stamp (x : Block) (g : Mem ℕ) (k i : ℕ) :=
  key x.count x.lo x.standard (x.first i) (x.individual g i) k

def Block.atSize (x : Block) (g : Mem ℕ) (k i : ℕ) :=
  if x.first i < k then x.hist k else g i

theorem first_ge (x : Block) (i : ℕ) : x.lo ≤ x.first i := le_max_left ..

namespace Chain
variable (c : Chain x X)
include c

theorem size_at (h : x.lo ≤ k) (v : k ≤ x.hi) (p : i < x.width) :
    (prefixAt x.width X k).1 i =
      x.atSize (prefixAt x.width X x.lo).1 k i := by
  induction k,h using Nat.le_induction with
  | base =>
    rw [Block.atSize,ite_eq_right (not_lt_of_ge (first_ge x i))]
  | succ k h u =>
    rw [prefixAt,size_next p,← c.mass h v,u (by omega)]
    by_cases b : x.first i ≤ k
    · rw [ite_eq_left ((c.entered h v p).mpr b), Block.atSize,ite_eq_left (by omega : x.first i < k+1)]
      rfl
    rw [ite_eq_right (mt (c.entered h v p).mp b),Block.atSize,Block.atSize,
      ite_eq_right (by omega : ¬ x.first i < k),ite_eq_right (by omega : ¬ x.first i < k+1)]

theorem sort_test (h : x.lo ≤ k) (v : k < x.hi) (p : i < x.width) :
    late (X k) (size x.width (X k)) (prefixAt x.width X k) i =
      choice x.standard (x.first i) (x.individual (prefixAt x.width X x.lo).1 i) k := by
  rw [late,← c.mass h v,c.size_at h v.le p,choice]
  by_cases t : k < x.first i
  · have y : X k i = false := Bool.eq_false_iff.mpr (mt (c.entered h v p).mp (not_le.mpr t))
    rw [ite_eq_left t,y,Bool.false_and]
  rw [(c.entered h v p).mpr (le_of_not_gt t),Bool.true_and,ite_eq_right t,Block.atSize]
  rcases lt_or_eq_of_le (le_of_not_gt t) with m|m
  · rw [ite_eq_left m,ite_eq_right m.ne'];rfl
  rw [ite_eq_right (by omega : ¬ x.first i < k),ite_eq_left m.symm,Block.individual,m]
end Chain

end

/-! The key orders axes exactly as in the successive decisions, with their block entry order used only to break ties. -/
theorem Chain.relative (c : Chain x X) (h : x.lo ≤ k) (v : k ≤ x.hi)
    (p : i < x.width) (q : j < x.width) :
    let s := prefixAt x.width X x.lo
    Before (x.stamp s.1 k i) (s.2.1 i) (x.stamp s.1 k j) (s.2.1 j) →
    (prefixAt x.width X k).2.1 i < (prefixAt x.width X k).2.1 j := by
  induction k,h using Nat.le_induction with
  | base =>
    dsimp only [Block.stamp,key]
    rw [ite_eq_right (not_lt_of_ge (first_ge x i)),ite_eq_right (not_lt_of_ge (first_ge x j))]
    simp only [Before,lt_self_iff_false,false_or,true_and,imp_self]
  | succ k h u =>
    dsimp only
    intro y
    unfold Block.stamp at y
    rw [next_key h,next_key h] at y
    have z := compare (key_range ..) (key_range ..)
      (lt_of_lt_of_le (show k < x.hi from v) c.bound) (fun e => share e) y
    rw [prefixAt]
    rcases z with ⟨r,b⟩|⟨r,b⟩
    · exact prior (Heavy.order ..) p q
        ((c.sort_test h v p).trans (r.trans (c.sort_test h v q).symm)) (u (by omega) b)
    exact behind (Heavy.order ..) p q ((c.sort_test h v p).trans r) ((c.sort_test h v q).trans b)

theorem Chain.stamp_bound (c : Chain x X) (g : Mem ℕ) (i : ℕ) :
    x.stamp g x.hi i ≤ 2*x.count := bound_index (key_range ..) c.bound

end

/-! Two permutations that agree on which axis precedes the other give the same integer rank at every address. -/
section
variable {f g : Mem ℕ}

def Permutes (n : ℕ) (f : Mem ℕ) :=
  Function.Injective (fun i : Fin n => f i.val) ∧ ∀ i < n, f i < n

theorem ranked_perm (s : State) (p : Ranked n s) : Permutes n s.2.1 := ⟨p.inj,p.small⟩

theorem num_before (r : Permutes n f) (h : i < n) :
    ((range n).filter (fun j => f j < f i)).card = f i := by
  let p := fun j : Fin n => (⟨f j.val,r.2 _ j.isLt⟩ : Fin n)
  have a : Function.Injective p := fun _ _ u => r.1 (congrArg Fin.val u)
  have t := Finite.surjective_of_injective a
  let U := (range n).filter (fun j => f j < f i)
  have z : U.image f = range (f i) := by
    ext j
    constructor
    · intro u
      obtain ⟨k,g,rfl⟩ := mem_image.mp u
      exact mem_range.mpr (mem_filter.mp g).2
    intro u
    obtain ⟨k,v⟩ := t ⟨j,(mem_range.mp u).trans (r.2 _ h)⟩
    have d : f k.val = j := congrArg Fin.val v
    exact mem_image.mpr ⟨k.val,mem_filter.mpr ⟨mem_range.mpr k.isLt,d.trans_lt (mem_range.mp u)⟩,d⟩
  have l : Set.InjOn f U := by
    intro j u k v e
    exact congrArg Fin.val (r.1 (a₁:=⟨j,mem_range.mp (mem_filter.mp u).1⟩)
      (a₂:=⟨k,mem_range.mp (mem_filter.mp v).1⟩) e)
  exact (card_image_of_injOn l).symm.trans ((congrArg Finset.card z).trans (card_range _))

theorem same_rank (r : Permutes n f) (s : Permutes n g)
    (p : ∀ i < n, ∀ j < n, f i < f j → g i < g j) (h : i < n) : f i = g i := by
  have q : (range n).filter (fun j => f j < f i) = (range n).filter (fun j => g j < g i) := by
    ext j
    simp only [mem_filter,mem_range,and_congr_right_iff]
    intro b
    refine ⟨p j b i h,fun u => ?_⟩
    rcases lt_trichotomy (f j) (f i) with v|v|v
    · exact v
    · have w : j = i := congrArg Fin.val (r.1 (a₁:=⟨j,b⟩) (a₂:=⟨i,h⟩) v)
      exact (ne_of_lt u (congrArg g w)).elim
    exact (u.not_ge (p i h j b v).le).elim
  exact (num_before r h).symm.trans ((congrArg Finset.card q).trans (num_before s h))

/-! Apply a stable counting sort to the ranks. Addresses are recovered by a single inverse permutation. -/
def keys (n : ℕ) (f g : Mem ℕ) :=
  tab 0 n (fun j => g (bucket f (fun _ => true) n j - 1))

def weave (n m : ℕ) (f g : Mem ℕ) :=
  tab 0 n (fun i => Seats.places (keys n f g) n m (f i))

theorem keys_at (r : Permutes n f) (g : Mem ℕ) (h : i < n) :
    keys n f g (f i) = g i := by
  rw [keys,tab_in _ _ (r.2 _ h)]
  rcases bucket_good f (fun _ => true) n (f i) with ⟨_,v⟩ | ⟨k,u,_,e,z⟩
  · exact (v i h rfl rfl).elim
  have t : k = i := congrArg Fin.val (r.1 (a₁:=⟨k,u⟩) (a₂:=⟨i,h⟩) e)
  rw [z,t]
  rfl

theorem keys_le (r : Permutes n f) (l : ∀ i < n, g i ≤ m) :
    ∀ i < n, keys n f g i ≤ m := by
  let p := fun j : Fin n => (⟨f j.val,r.2 _ j.isLt⟩ : Fin n)
  have a : Function.Injective p := fun _ _ u => r.1 (congrArg Fin.val u)
  intro i h
  obtain ⟨k,v⟩ := (Finite.surjective_of_injective a) ⟨i,h⟩
  have e : f k.val = i := congrArg Fin.val v
  rw [← e,keys_at r _ k.isLt]
  exact l _ k.isLt

theorem weave_perm (r : Permutes n f) (l : ∀ i < n, g i ≤ m) :
    Permutes n (weave n m f g) := by
  have c := keys_le r l
  constructor
  · intro i j e
    dsimp only [weave] at e
    rw [tab_in _ _ i.isLt,tab_in _ _ j.isLt] at e
    exact r.1 (Seats.unique c (r.2 _ i.isLt) (r.2 _ j.isLt) e)
  intro i h
  rw [weave,tab_in _ _ h]
  exact Seats.bounded c (r.2 _ h)

theorem weave_before (r : Permutes n f) (l : ∀ i < n, g i ≤ m) (a : i < n) (b : j < n)
    (h : Before (g i) (f i) (g j) (f j)) : weave n m f g i < weave n m f g j := by
  have c := keys_le r l
  rw [weave,tab_in _ _ a,tab_in _ _ b]
  rw [← keys_at r g a,← keys_at r g b] at h
  rcases h with t|⟨t,w⟩
  · exact Seats.key_lt c (r.2 _ a) (r.2 _ b) t
  exact Seats.stable c (r.2 _ b) w t

end

/-! After any nonempty block, the two numeric arrays agree everywhere with the result of all of the stable updates. -/
section

abbrev Values := Mem ℕ × Mem ℕ

def values (s : State) : Values := (s.1,s.2.1)

def Block.codes (x : Block) (v : Values) :=
  tab 0 x.width (x.stamp v.1 x.hi)

def Block.move (x : Block) (v : Values) : Values :=
  (tab 0 x.width (x.atSize v.1 x.hi),weave x.width (2*x.count) v.2 (x.codes v))

variable {x : Block}

theorem Chain.rank (c : Chain x X) (a : i < x.width) :
    let u := values (prefixAt x.width X x.lo)
    weave x.width (2*x.count) u.2 (x.codes u) i = (prefixAt x.width X x.hi).2.1 i := by
  let v := values (prefixAt x.width X x.lo)
  have y : Permutes x.width v.2 := ranked_perm _ (Heavy.order ..)
  have l : ∀ i < x.width, x.codes v i ≤ 2*x.count := by
    intro j b
    rw [Block.codes,tab_in _ _ b]
    exact c.stamp_bound _ _
  apply same_rank (weave_perm y l) (ranked_perm _ (Heavy.order ..)) _ a
  intro i h j g b
  apply c.relative c.order le_rfl h g
  by_contra q
  have w : v.2 i ≠ v.2 j := by
    intro e
    have p : i = j := congrArg Fin.val (y.1 (a₁:=⟨i,h⟩) (a₂:=⟨j,g⟩) e)
    exact b.ne (congrArg _ p)
  apply b.not_ge
  apply le_of_lt
  apply weave_before y l g h
  rw [Block.codes,tab_in _ _ h,tab_in _ _ g]
  change ¬Before (x.stamp v.1 x.hi i) (v.2 i) (x.stamp v.1 x.hi j) (v.2 j) at q
  unfold Before at *
  omega

theorem Chain.exact (c : Chain x X) (g : x.lo < x.hi) :
    x.move (values (prefixAt x.width X x.lo)) = values (prefixAt x.width X x.hi) := by
  apply Prod.ext
  · funext i
    change tab 0 x.width _ i = (prefixAt x.width X x.hi).1 i
    by_cases h : i < x.width
    · rw [tab_in _ _ h]; exact (c.size_at c.order le_rfl h).symm
    rw [tab_out _ _ (le_of_not_gt h)]
    obtain ⟨k,e⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : x.hi ≠ 0)
    simp only [e,prefixAt,advance,tab_out _ _ (le_of_not_gt h)]
  funext i
  by_cases h : i < x.width
  · exact c.rank h
  obtain ⟨k,e⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : x.hi ≠ 0)
  simp only [Block.move,values,weave,e,prefixAt,advance,Seats.arrange,Seats.places,tab_out _ _ (le_of_not_gt h)]

end

/-! Stable partition by a single bounded index, retaining the original order when keys tie. -/
section
open Seats

theorem paid_sizes (x : ι → Query) (b : Budget T) (u : ∀ i, ((x i).1.1:ℝ) ≤ T i)
    (w : ∀ i, (((x i).1.2+1:ℕ):ℝ) ≤ T i) :
    Paid F x (fun i => (starts (counts (x i).2 (x i).1.1).1 ((x i).1.2+1)).2) T := by
  have a := Fixed.var (X:=Query) (F:=F)
  have v := Fixed.var (X:=(Query × ℕ) × Seats.Pair) (F:=F)
  have k := v.fst.fst.snd.get v.fst.snd
  have e := v.snd.fst.get k
  have c : Paid F x (fun i => Seats.counts (x i).2 (x i).1.1) T :=
    a.fst.fst.payScan ((Fixed.num 0).empty.pair (Fixed.num 0).empty)
      ((v.snd.fst.put k (e.inc (Fixed.num 1))).pair (v.snd.snd.put v.fst.snd e)) _ b u
  have d := Fixed.var (X:=ℕ × Mem ℕ) (F:=F)
  have y := Fixed.var (X:=((ℕ × Mem ℕ) × ℕ) × Ids) (F:=F)
  have l := (((a.fst.snd.inc (Fixed.num 1)).paid x b).pair c.fst).seq
    (d.fst.payScan ((Fixed.num 0).pair (Fixed.num 0).empty)
      ((y.snd.fst.inc (y.fst.fst.snd.get y.fst.snd)).pair (y.snd.snd.put y.fst.snd y.snd.fst))
      _ b w)
  exact l.snd

theorem paid_hist (x : ι → Block) (b : Budget T) (u : ∀ i, ((x i).width:ℝ) ≤ T i)
    (w : ∀ i, (((x i).count+2:ℕ):ℝ) ≤ T i) :
    Paid F x (fun i => (x i).hist) T := by
  have y := Fixed.var (F:=F) (X:=Block)
  exact ((y.fst.fst.pair (y.fst.snd.inc (.num 1))).pair y.snd.snd).paid x b |>.seq
    (paid_sizes _ b u w)

abbrev Reorder := (ℕ × ℕ) × Mem ℕ × Mem ℕ

theorem paid_weave (x : ι → Reorder) (b : Budget T) (u : ∀ i, ((x i).1.1:ℝ) ≤ T i)
    (w : ∀ i, (((x i).1.2+1:ℕ):ℝ) ≤ T i) :
    Paid F x (fun i => weave (x i).1.1 (x i).1.2 (x i).2.1 (x i).2.2) T := by
  have a := Fixed.var (F:=F) (X:=Reorder)
  have y := Fixed.var (F:=F) (X:=Reorder × ℕ)
  have z := a.fst.fst.bucket (y.fst.snd.fst.get y.snd) (.bit true) x b u
  have c := Fixed.var (F:=F) (X:=(ℕ × Mem ℕ × Mem ℕ) × ℕ)
  have h := Fixed.var (F:=F) (X:=ℕ × Mem ℕ × Mem ℕ)
  have e := a.paid x b
  have p := (e.fst.fst.pair (e.snd.snd.pair z)).seq
    (h.fst.payTab (.num 0) (c.fst.snd.fst.get ((c.fst.snd.snd.get c.snd).dec (.num 1))) _ b u)
  have v := (e.fst.pair p).seq (Seats.paid _ b u w)
  exact (e.fst.fst.pair (e.snd.fst.pair v.snd.fst)).seq
    (h.fst.payTab (.num 0) (c.fst.snd.snd.get (c.fst.snd.fst.get c.snd)) _ b u)

end

end

end NR53.Heavy.Group
