import Mathlib.Data.Finset.Basic
import Mathlib.Data.Nat.Log

/-!
# Binary union histories

Number the leaves of a binary tree from left to right after putting
the heavier child first at each join. These are analysis indices, not
arrival times or scan keys. One may complete a forest with future joins.
All claims below hold for any increasing join times.
-/

namespace GMP.Search

/-- A join of two intervals [lo,mid) and [mid,hi). -/
structure Cell where
  lo : ℕ
  mid : ℕ
  hi : ℕ
  date : ℕ
  deriving DecidableEq, Repr

namespace Cell

def width (v : Cell) : ℕ := v.hi - v.lo

def tailSize (v : Cell) (x : ℕ) : ℕ := v.hi - x

def Contains (v : Cell) (x : ℕ) : Prop := v.lo ≤ x ∧ x < v.hi

def Cross (v : Cell) (x y : ℕ) : Prop :=
  v.Contains x ∧ v.Contains y ∧ ((x < v.mid ∧ v.mid ≤ y) ∨ (y < v.mid ∧ v.mid ≤ x))

def Left (u v : Cell) : Prop := v.lo ≤ u.lo ∧ u.hi ≤ v.mid

def Right (u v : Cell) : Prop := v.mid ≤ u.lo ∧ u.hi ≤ v.hi

/-- Strictly below, with the extra condition furnished by heavy-first order. -/
structure Below (u v : Cell) : Prop where
  earlier : u.date < v.date
  side : u.Left v ∨ u.Right v
  large : v.width < 2*u.width → u.lo = v.lo ∧ u.hi ≤ v.mid

variable {u v : Cell} {x y : ℕ}

theorem Contains.tail_pos (h : v.Contains x) : 0 < v.tailSize x := Nat.sub_pos_of_lt h.2

theorem Contains.tail_le (h : v.Contains x) : v.tailSize x ≤ v.width :=
  Nat.sub_le_sub_left h.1 _

theorem Below.axes (h : u.Below v) (hv : v.lo < v.mid ∧ v.mid < v.hi) :
    v.lo ≤ u.lo ∧ u.hi ≤ v.hi := by
  rcases h.side with h | h
  · exact ⟨h.1,h.2.trans hv.2.le⟩
  · exact ⟨hv.1.le.trans h.1,h.2⟩

theorem Below.exclusive (h : u.Below v) (hx : u.Contains x) (hy : u.Contains y) :
    ¬v.Cross x y := by
  rcases h.side with h | h <;> simp only [Left, Right, Contains, Cross] at * <;> omega

end Cell

/-- A binary union tree. The date can be a serial operation number. -/
inductive MergeTree where
  | leaf
  | join (date : ℕ) (left right : MergeTree)
  deriving Repr

namespace MergeTree

def count : MergeTree → ℕ
  | .leaf => 1
  | .join _ a b => a.count + b.count

def last : MergeTree → ℕ
  | .leaf => 0
  | .join t _ _ => t

def Valid : MergeTree → Prop
  | .leaf => True
  | .join t a b => a.Valid ∧ b.Valid ∧ a.last < t ∧ b.last < t ∧ b.count ≤ a.count

/-- Complete a binary join in heavy-first order. -/
def merge (t : ℕ) (a b : MergeTree) : MergeTree :=
  if b.count ≤ a.count then .join t a b else .join t b a

theorem valid_merge {t : ℕ} {a b : MergeTree} (ha : a.Valid) (hb : b.Valid)
    (h1 : a.last < t) (h2 : b.last < t) : (merge t a b).Valid := by
  unfold merge
  split
  · exact ⟨ha,hb,h1,h2,by assumption⟩
  · exact ⟨hb,ha,h2,h1,by omega⟩

theorem count_merge (t : ℕ) (a b : MergeTree) :
    (merge t a b).count = a.count + b.count := by
  unfold merge
  split <;> simp only [count]
  omega

theorem count_pos (T : MergeTree) : 0 < T.count := by
  induction T with
  | leaf => exact Nat.one_pos
  | join _ _ _ ha hb => rw [count]; omega

/-- All merge cells, with the first leaf index set to a. -/
def cells : MergeTree → ℕ → Finset Cell
  | .leaf, _ => ∅
  | .join t l r, a =>
    insert ⟨a, a+l.count, a+(l.count+r.count), t⟩ (l.cells a ∪ r.cells (a+l.count))

variable {T : MergeTree} {a x y : ℕ} {u v : Cell}

theorem bounds (hT : T.Valid) (hu : u ∈ T.cells a) :
    a ≤ u.lo ∧ u.lo < u.mid ∧ u.mid < u.hi ∧ u.hi ≤ a + T.count ∧ u.date ≤ T.last := by
  induction T generalizing a with
  | leaf => simp [cells] at hu
  | join t l r ihl ihr =>
    simp only [cells, Finset.mem_insert, Finset.mem_union] at hu
    obtain ⟨hl,hr,hl',hr',_⟩ := hT
    rw [last,count]
    rcases hu with rfl | hu | hu
    · have := l.count_pos
      have := r.count_pos
      simp only
      omega
    · have := ihl hl hu
      omega
    · have := ihr hr hu
      omega

/-- More than half the leaves forces a descendant onto the heavy chain. -/
theorem begins_at_left (hT : T.Valid) (hu : u ∈ T.cells a) (hb : T.count < 2*u.width) :
    u.lo = a := by
  induction T generalizing a with
  | leaf => simp [cells] at hu
  | join t l r ihl _ =>
    simp only [cells, Finset.mem_insert, Finset.mem_union] at hu
    obtain ⟨hl,hr,_,_,hh⟩ := hT
    rw [count] at hb
    rcases hu with rfl | hu | hu
    · rfl
    · exact ihl hl hu (by omega)
    · have := bounds hr hu
      unfold Cell.width at hb
      omega


/-- Two merge cells sharing a leaf are nested in the order of their dates. -/
theorem nested (hT : T.Valid) (hu : u ∈ T.cells a) (hv : v ∈ T.cells a)
    (hx : u.Contains x) (hy : v.Contains x) (hd : u.date ≤ v.date) :
    u = v ∨ u.Below v := by
  induction T generalizing a with
  | leaf => simp [cells] at hu
  | join t l r ihl ihr =>
    simp only [cells, Finset.mem_insert, Finset.mem_union] at hu hv
    obtain ⟨hl,hr,hl',hr',hh⟩ := hT
    rcases hu with hu | hu | hu <;> rcases hv with hv | hv | hv
    · exact Or.inl (hu.trans hv.symm)
    · subst u
      have := bounds hl hv
      simp only at hd
      omega
    · subst u
      have := bounds hr hv
      simp only at hd
      omega
    · subst v
      have hb := bounds hl hu
      right
      refine ⟨hb.2.2.2.2.trans_lt hl', Or.inl ⟨hb.1,hb.2.2.2.1⟩,?_⟩
      intro h
      refine ⟨begins_at_left hl hu ?_,hb.2.2.2.1⟩
      simp only [Cell.width] at h ⊢
      omega
    · exact ihl hl hu hv
    · have h1 := bounds hl hu
      have h2 := bounds hr hv
      unfold Cell.Contains at hx hy
      omega
    · subst v
      have hb := bounds hr hu
      right
      refine ⟨hb.2.2.2.2.trans_lt hr', Or.inr ⟨hb.1,?_⟩,?_⟩
      · simp only
        omega
      · intro h
        simp only [Cell.width] at h
        omega
    · have h1 := bounds hr hu
      have h2 := bounds hl hv
      unfold Cell.Contains at hx hy
      omega
    · exact ihr hr hu hv

theorem nested_lt (hT : T.Valid) (hu : u ∈ T.cells a) (hv : v ∈ T.cells a)
    (hx : u.Contains x) (hy : v.Contains x) (hd : u.date < v.date) : u.Below v := by
  rcases nested hT hu hv hx hy hd.le with rfl | h
  · exact (Nat.lt_irrefl _ hd).elim
  · exact h

theorem ends_mono (hT : T.Valid) (hu : u ∈ T.cells a) (hv : v ∈ T.cells a)
    (hx : u.Contains x) (hy : v.Contains x) (hd : u.date ≤ v.date) :
    u.width ≤ v.width ∧ u.tailSize x ≤ v.tailSize x := by
  rcases nested hT hu hv hx hy hd with rfl | h
  · exact ⟨le_rfl,le_rfl⟩
  · have b := bounds hT hv
    obtain ⟨hl,hr⟩ := h.axes ⟨b.2.1,b.2.2.1⟩
    unfold Cell.width Cell.tailSize
    omega

theorem same_date (hT : T.Valid) (hu : u ∈ T.cells a) (hv : v ∈ T.cells a)
    (hx : u.Contains x) (hy : v.Contains x) (hd : u.date = v.date) : u = v := by
  rcases nested hT hu hv hx hy hd.le with h | h
  · exact h
  · exact (hd.not_lt h.earlier).elim

theorem cross_exists (hx : a ≤ x ∧ x < a+T.count) (hy : a ≤ y ∧ y < a+T.count)
    (hne : x ≠ y) : ∃ v ∈ T.cells a, v.Cross x y := by
  induction T generalizing a with
  | leaf => simp only [count] at hx hy; omega
  | join t l r ihl ihr =>
    rw [count] at hx hy
    rw [cells]
    by_cases hl : x < a+l.count
    · by_cases hl' : y < a+l.count
      · obtain ⟨v,hv,hm⟩ := ihl ⟨hx.1,hl⟩ ⟨hy.1,hl'⟩
        exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_union_left _ hv),hm⟩
      · exact ⟨_,Finset.mem_insert_self _ _,hx,hy,Or.inl ⟨hl,le_of_not_gt hl'⟩⟩
    · by_cases hl' : y < a+l.count
      · exact ⟨_,Finset.mem_insert_self _ _,hx,hy,Or.inr ⟨hl',le_of_not_gt hl⟩⟩
      · obtain ⟨v,hv,hm⟩ := ihr (a := a+l.count) (by omega) (by omega)
        exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_union_right _ hv),hm⟩

theorem cross_unique (hT : T.Valid) (hu : u ∈ T.cells a) (hv : v ∈ T.cells a)
    (h : u.Cross x y) (h' : v.Cross x y) : u = v := by
  rcases le_total u.date v.date with hd | hd
  · rcases nested hT hu hv h.1 h'.1 hd with he | he
    · exact he
    · exact (he.exclusive h.1 h.2.1 h').elim
  · rcases nested hT hv hu h'.1 h.1 hd with he | he
    · exact he.symm
    · exact (he.exclusive h'.1 h'.2.1 h).elim

/-- Two distinct leaves are connected once a join contains both. -/
def Connected (T : MergeTree) (time x y : ℕ) : Prop :=
  x = y ∨ ∃ v ∈ T.cells 0, v.Contains x ∧ v.Contains y ∧ v.date ≤ time

theorem connected_iff (hT : T.Valid) (hv : v ∈ T.cells 0)
    (h : v.Cross x y) (time : ℕ) :
    T.Connected time x y ↔ v.date ≤ time := by
  constructor
  · rintro (eq | ⟨u,hu,hx,hy,hd⟩)
    · have := h.2.2
      omega
    · by_contra hn
      have hb := nested_lt hT hu hv hx h.1 (hd.trans_lt (lt_of_not_ge hn))
      exact hb.exclusive hx hy h
  · exact fun hd => Or.inr ⟨v,hv,h.1,h.2.1,hd⟩

end MergeTree

end GMP.Search
