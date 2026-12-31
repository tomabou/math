import NR53.BisectCost

/-! A segment tree for positive priorities with zero denoting absence. A node saves one minimum, its multiplicity, and three statistics of the occupied addresses. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.PriorityTree
open Finset
variable {F : Type} [Field F] [DecidableEq F]
  {n j k q l i m b v : ℕ} {s t : Finset ℕ} {a : Mem ℕ} {ι : Type*}

section

abbrev Item := ((ℕ × ℕ) × ℕ) × ℕ × ℕ × ℕ
variable {x y : Item}

def key (x : Item) := x.1.1.1
def winner (x : Item) := x.1.1.2
def ties (x : Item) := x.1.2
def last (x : Item) := x.2.1
def size (x : Item) := x.2.2.1
def weight (x : Item) := x.2.2.2

def empty : Item := (((0,0),0),0,0,0)

def single (i v : ℕ) : Item :=
  if decide (v = 0) then empty else (((v,i),1),i,1,i)

def join (x y : Item) : Item :=
  if decide (key x = 0) then y else
  if decide (key y = 0) then x else
  let d := if decide (key y < key x) then y.1 else
    if decide (key x < key y) then x.1 else (x.1.1,ties x+ties y)
  (d,max (last x) (last y),size x + size y,weight x + weight y)

def equalAt (a : Mem ℕ) (s : Finset ℕ) (k : ℕ) := s.filter (fun i => a i = k)

structure Shows (a : Mem ℕ) (s : Finset ℕ) (x : Item) : Prop where
  order : ∀ i ∈ s, 0 < key x ∧ key x ≤ a i ∧ i ≤ last x
  pick : 0 < key x → winner x ∈ s ∧ a (winner x) = key x ∧ last x ∈ s
  multiple : ties x = (equalAt a s (key x)).card
  count : size x = s.card
  total : weight x = ∑ i ∈ s, i

theorem vacant (a : Mem ℕ) : Shows a ∅ empty := by
  constructor <;> simp [key,empty,ties,equalAt,size,weight]
  exact (congrArg card (show (∅ : Finset ℕ).filter (fun i => a i = 0) = ∅ by ext; simp)).symm

theorem lone (a : Mem ℕ) (i : ℕ) :
    Shows a (({i} : Finset ℕ).filter (fun j => a j ≠ 0)) (single i (a i)) := by
  by_cases h : a i = 0
  · simpa [single,h,Finset.filter_singleton] using vacant a
  have p := Nat.pos_of_ne_zero h
  constructor <;> simp [single,h,key,ties,last,winner,size,weight,equalAt,p,Finset.filter_singleton]

namespace Shows

theorem vacant_of (u : Shows a s x) (b : key x = 0) : s = ∅ :=
  Finset.eq_empty_of_forall_notMem (fun i g => (u.order i g).1.ne' b)

theorem larger (u : Shows a s x) (b : k < key x) : equalAt a s k = ∅ := by
  apply eq_empty_of_forall_notMem
  intro i w
  obtain ⟨m,e⟩ := mem_filter.mp w
  exact b.not_ge ((u.order i m).2.1.trans_eq e)

theorem right_end (u : Shows a s x) (w : Shows a t y)
    (b : 0 < key x) (c : 0 < key y) : max (last x) (last y) ∈ s ∪ t := by
  rcases le_total (last x) (last y) with e|e
  · rw [max_eq_right e]; exact mem_union_right _ (w.pick c).2.2
  rw [max_eq_left e]; exact mem_union_left _ (u.pick b).2.2

end Shows

end

/-! Combining disjoint sets of entries maintains the minimum, its multiplicity, and the support statistics. -/
namespace Shows
variable {x y : Item}

theorem two (u : Shows a s x) (w : Shows a t y) (d : Disjoint s t)
    (b : 0 < key x) (c : 0 < key y)
    (k i r : ℕ) (e : k = min (key x) (key y))
    (z : i ∈ s ∪ t) (f : a i = k)
    (g : r = (equalAt a s k).card + (equalAt a t k).card) :
    Shows a (s ∪ t) (((k,i),r),max (last x) (last y),size x + size y,weight x + weight y) := by
  constructor
  · intro j hj
    change 0 < k ∧ k ≤ a j ∧ j ≤ max (last x) (last y)
    rw [e]
    refine ⟨lt_min b c, ?_⟩
    rcases mem_union.mp hj with h|h
    · exact ⟨(min_le_left _ _).trans (u.order j h).2.1, le_max_of_le_left (u.order j h).2.2⟩
    exact ⟨(min_le_right _ _).trans (w.order j h).2.1, le_max_of_le_right (w.order j h).2.2⟩
  · exact fun _ => ⟨z,f,u.right_end w b c⟩
  · change r = (equalAt a (s ∪ t) k).card
    have j : equalAt a (s ∪ t) k = equalAt a s k ∪ equalAt a t k := by
      ext; simp [equalAt,or_and_right]
    have dj : Disjoint (equalAt a s k) (equalAt a t k) :=
      d.mono (filter_subset _ _) (filter_subset _ _)
    rw [j,card_union_of_disjoint dj,g]
  · change size x + size y = _
    rw [u.count,w.count,card_union_of_disjoint d]
  · change weight x + weight y = _
    rw [u.total,w.total,sum_union d]

theorem joined (u : Shows a s x) (w : Shows a t y) (d : Disjoint s t) :
    Shows a (s ∪ t) (join x y) := by
  by_cases b : key x = 0
  · simpa [join,b,u.vacant_of b] using w
  by_cases c : key y = 0
  · simpa [join,b,c,w.vacant_of c] using u
  have bx := Nat.pos_of_ne_zero b
  have cy := Nat.pos_of_ne_zero c
  have h := u.two w d bx cy
  rcases lt_trichotomy (key x) (key y) with f|f|f
  · simp only [join,decide_eq_true_eq,ite_eq_right b,ite_eq_right c,ite_eq_right f.not_gt,ite_eq_left f]
    apply h (key x) (winner x) (ties x) (min_eq_left f.le).symm
      (mem_union_left _ (u.pick bx).1) (u.pick bx).2.1
    rw [w.larger f,card_empty,add_zero,u.multiple]
  · simp only [join,decide_eq_true_eq,ite_eq_right c,ite_eq_right (lt_irrefl (key y)),f]
    apply h (key x) (winner x) _ (min_eq_left f.le).symm
      (mem_union_left _ (u.pick bx).1) (u.pick bx).2.1
    rw [w.multiple,u.multiple,f]
  · simp only [join,decide_eq_true_eq,ite_eq_right b,ite_eq_right c,ite_eq_left f]
    apply h (key y) (winner y) (ties y) (min_eq_right f.le).symm
      (mem_union_right _ (w.pick cy).1) (w.pick cy).2.1
    rw [u.larger f,card_empty,zero_add,w.multiple]

end Shows

/-! The mathematical tree represented by the table. Its root covers exactly the nonzero entries of a bounded array. -/
def model (a : Mem ℕ) : ℕ → ℕ → Item
  | 0,i => single i (a i)
  | k+1,i => join (model a k (2*i)) (model a k (2*i+1))

def zone (k i : ℕ) := Ico (i*2^k) ((i+1)*2^k)

theorem split_zone (k i : ℕ) :
    zone (k+1) i = zone k (2*i) ∪ zone k (2*i+1) ∧
    Disjoint (zone k (2*i)) (zone k (2*i+1)) := by
  have l : i*2^(k+1) = (2*i)*2^k := by ring
  have r : (i+1)*2^(k+1) = (2*i+1+1)*2^k := by ring
  have a := Nat.mul_le_mul_right (2^k) (Nat.le_succ (2*i))
  have b := Nat.mul_le_mul_right (2^k) (Nat.le_succ (2*i+1))
  simp only [Nat.succ_eq_add_one] at a b
  constructor
  · ext j
    simp only [zone,mem_Ico,l,r,mem_union]; omega
  · rw [disjoint_left]; simp only [zone,mem_Ico]; intros; omega

theorem levels (a : Mem ℕ) (k i : ℕ) :
    Shows a ((zone k i).filter (fun j => a j ≠ 0)) (model a k i) := by
  induction k generalizing i with
  | zero =>
    have h : zone 0 i = {i} := by ext; simp [zone]
    rw [h]; exact lone a i
  | succ k ih =>
    obtain ⟨e,d⟩ := split_zone k i
    rw [model,e,filter_union]
    exact (ih _).joined (ih _) (d.mono (filter_subset _ _) (filter_subset _ _))

def support (n : ℕ) (a : Mem ℕ) := (range n).filter (fun j => a j ≠ 0)

theorem inside {n : ℕ} (a : Mem ℕ) (h : ∀ i, n ≤ i → a i = 0) :
    (zone (Bisect.depth n) 0).filter (fun j => a j ≠ 0) = support n a := by
  have b : n < 2^Bisect.depth n := by
    unfold Bisect.depth logFactor
    exact (show n < n+2 by omega).trans (Nat.lt_pow_succ_log_self (by decide) _)
  ext i
  simp [zone,support]
  have := h i
  omega

/-! A persistent table of levels. One point assignment recomputes the path to the root. -/
abbrev Board := Mem (Mem Item)
def clear : Board := fun _ _ => empty

def top (n : ℕ) (B : Board) := B (Bisect.depth n) 0

structure Valid (n : ℕ) (a : Mem ℕ) (B : Board) : Prop where
  small : ∀ i, n ≤ i → a i = 0
  exact_at : ∀ k ≤ Bisect.depth n, B k = model a k

theorem Valid.shows {B : Board} (h : Valid n a B) : Shows a (support n a) (top n B) := by
  rw [top,h.exact_at _ le_rfl,← inside a h.small]
  exact levels ..

theorem fresh (n : ℕ) : Valid n (fun _ => 0) clear := by
  refine ⟨fun _ _ => rfl,?_⟩
  have h (k i : ℕ) : model (fun _ => 0) k i = empty := by
    induction k generalizing i with
    | zero => rfl
    | succ k ih => rw [model,ih,ih]; rfl
  exact fun k _ => funext fun i => (h k i).symm

def start (B : Board) (i v : ℕ) := (i,store B 0 (store (B 0) i (single i v)))

def rise (k : ℕ) (s : ℕ × Board) :=
  let p := s.1/2
  let t := s.2 k
  (p,store s.2 (k+1) (store (s.2 (k+1)) p (join (t (2*p)) (t (2*p+1)))))

def path (B : Board) (i v : ℕ) := scan (start B i v) rise

def update (n : ℕ) (B : Board) (i v : ℕ) := (path B i v (Bisect.depth n)).2

theorem parent (i k : ℕ) : i/2^(k+1) = i/2^k/2 := by rw [pow_succ,Nat.div_div_eq_div_mul]

theorem unaffected (a : Mem ℕ) (i v k j : ℕ) (h : j ≠ i/2^k) :
    model (store a i v) k j = model a k j := by
  induction k generalizing j with
  | zero =>
    simp only [pow_zero,Nat.div_one] at h
    rw [model,model,store_other _ _ h]
  | succ k ih =>
    rw [parent] at h
    rw [model,model,ih _ (by omega),ih _ (by omega)]

/-! Invariant of the upward scan, including all unchanged addresses outside the updated path. -/
section
variable {B : Board}

theorem Valid.climb (h : Valid n a B) (i v : ℕ) (lk : k ≤ Bisect.depth n) :
    (path B i v k).1 = i/2^k ∧
    (∀ j ≤ k, (path B i v k).2 j = model (store a i v) j) ∧
    (∀ j, k < j → (path B i v k).2 j = B j) := by
  induction k with
  | zero =>
    refine ⟨by simp [path,scan,start],?_,fun j hj => store_other _ _ (by omega)⟩
    intro j hj
    obtain rfl := Nat.eq_zero_of_le_zero hj
    change store B 0 (store (B 0) i (single i v)) 0 = _
    rw [store_same,h.exact_at 0 (by omega)]
    funext l
    by_cases w : l = i
    · subst l; rw [store_same,model,store_same]
    rw [store_other _ _ w,model,model,store_other _ _ w]
  | succ k ih =>
    obtain ⟨u,r,e⟩ := ih (by omega)
    change (rise k (path B i v k)).1 = _ ∧
      (∀ j ≤ k+1, (rise k (path B i v k)).2 j = _) ∧
      (∀ j, k+1 < j → (rise k (path B i v k)).2 j = B j)
    simp only [rise,u,← parent]
    refine ⟨trivial,?_,fun _ hj => (store_other _ _ (ne_of_gt hj)).trans (e _ (by omega))⟩
    intro j hj
    by_cases d : j = k+1
    · subst j
      rw [store_same,r k le_rfl,e (k+1) (by omega),h.exact_at _ lk]
      funext l
      by_cases w : l = i/2^(k+1)
      · subst l; rw [store_same]; rfl
      rw [store_other _ _ w,unaffected _ _ _ _ _ w]
    rw [store_other _ _ d,r _ (by omega)]

theorem Valid.set (h : Valid n a B) (hi : i < n) (v : ℕ) :
    Valid n (store a i v) (update n B i v) :=
  ⟨fun j hj => (store_other _ _ (show j ≠ i by omega)).trans (h.small j hj),
   (h.climb i v le_rfl).2.1⟩

end

end NR53.PriorityTree
