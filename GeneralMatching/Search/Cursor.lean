import GeneralMatching.Search.Pivot

/-! 登った道は逆順のリストで積む。各訪問印にその時点のリストへの参照を持たせる。 -/
namespace GM.Search
open Finset
noncomputable section
open WM WM.Machine

abbrev Cursor := ℕ × Road × Trie.T Road
abbrev Duo := Cursor × Cursor

def beginAt (i : ℕ) : Cursor := (i,[],.empty)
def push (n : ℕ) (c : Cursor) (a : Slab) : Cursor :=
  (a.2.2.2.2,a::c.2.1,Trie.set Trie.first n c.2.2 c.1 (some c.2.1))
def march (n : ℕ) (c : Cursor) (a : Option Slab) := a.elim c (push n c)
def StepsAt (B : Board) (s : Paint) (i : ℕ) (a : Option Slab) :=
  a.elim (s i = start) fun b => b.1 = i ∧ Hop B s i b.2.1 b.2.2.1 b.2.2.2.1 b.2.2.2.2
def Steers (B : Board) (s : Paint) (r : ℕ → Option Slab) :=
  ∀ i ∈ light B s, StepsAt B s i (r i)

def logSet (c : Cursor) := feet c.2.1.reverse

structure Visited (B : Board) (s : Paint) (n i : ℕ) (c : Cursor) : Prop where
  trail : Trail B s i c.2.1.reverse c.1
  log : ∀ x < 2^n, (Trie.get n c.2.2 x).elim (x ∉ logSet c) fun v =>
    Trail B s i v.reverse x ∧ feet v.reverse ⊆ logSet c ∧ x ∈ logSet c

variable {B B' : Board} {s t : Paint} {i j k a b e f g u v x z d n : ℕ} {S T : Nodes}

variable {c u' : Cursor} {a' : Option Slab} {y : Slab}

theorem Visited.init (n : ℕ) (h : i ∈ light B s) : Visited B s n i (beginAt i) :=
  ⟨Trail.stop h,fun _ _ => by simp [beginAt,logSet]⟩

theorem Visited.index (v : Visited B s n i c) : c.1 ∈ light B s := v.trail.endAt

theorem Visited.length (v : Visited B s n i c) (l : Forest B s) : c.2.1.length < B.R.card := by
  simpa using v.trail.length l

theorem Visited.here (v : Visited B s n i c) (sm : Peel.Short n B.R) : c.1 < 2^n :=
  sm _ (mem_light.mp v.index).1

theorem log_push (n : ℕ) (c : Cursor) (a : Slab) (eq : a.1 = c.1) :
    logSet (push n c a) = insert c.1 (logSet c) := by
  simp [logSet,push,List.reverse_cons,eq,union_comm]

theorem Visited.push (v : Visited B s n i c) (sm : Peel.Short n B.R)
    (z : StepsAt B s c.1 (some y)) : Visited B s n i (push n c y) := by
  obtain ⟨i',j,f,e,k⟩ := y
  obtain ⟨hi,h⟩ : i' = c.1 ∧ Hop B s c.1 j f e k := z
  subst i'
  have eq := log_push n c (c.1,j,f,e,k) rfl
  constructor
  · simp only [Search.push,List.reverse_cons]
    exact v.trail.append (.step h (.stop h.parent_mem))
  intro x hx
  rw [eq]
  simp only [Search.push,Trie.get_set _ _ _ (v.here sm) hx]
  by_cases a : x = c.1
  · subst x
    rw [if_pos rfl]; exact ⟨v.trail,subset_insert ..,mem_insert_self ..⟩
  rw [if_neg a]
  have old := v.log x hx
  cases he : Trie.get n c.2.2 x with
  | none =>
    rw [he] at old
    exact fun h => old ((mem_insert.mp h).resolve_left a)
  | some p =>
    rw [he] at old
    obtain ⟨a,b,d⟩ := old
    exact ⟨a,b.trans (subset_insert ..),mem_insert_of_mem d⟩

theorem Visited.march (v : Visited B s n i c) (sm : Peel.Short n B.R)
    (z : StepsAt B s c.1 a') : Visited B s n i (march n c a') := by
  cases a' with
  | none => exact v
  | some => exact v.push sm z

theorem log_march (n : ℕ) (c : Cursor) (z : StepsAt B s c.1 a') :
    logSet (march n c a') ⊆ insert c.1 (logSet c) := by
  cases a' with
  | none => exact subset_insert ..
  | some y => exact le_of_eq (log_push n c y z.1)

theorem march_length (n : ℕ) (c : Cursor) (a : Option Slab) :
    (march n c a).2.1.length = c.2.1.length + if a.isSome then 1 else 0 := by
  cases a <;> rfl

structure Walking (B : Board) (s : Paint) (n i j : ℕ) (c t : Cursor) : Prop where
  left : Visited B s n i c
  right : Visited B s n j t
  apart : Disjoint (logSet c) (logSet t)
  left_le : s c.1 ≠ start → t.2.1.length ≤ c.2.1.length
  right_le : s t.1 ≠ start → c.2.1.length ≤ t.2.1.length

theorem Walking.swap (h : Walking B s n i j c u') :
    Walking B s n j i u' c := ⟨h.right,h.left,h.apart.symm,h.right_le,h.left_le⟩

theorem Walking.init (n : ℕ) (a : i ∈ light B s) (b : j ∈ light B s) :
    Walking B s n i j (beginAt i) (beginAt j) :=
  ⟨.init n a,.init n b,by simp [beginAt,logSet],fun _ => le_rfl, fun _ => le_rfl⟩

theorem Walking.next_le (h : Walking B s n i j c u') (u : StepsAt B s c.1 a') (b : Option Slab)
    (hn : s (march n c a').1 ≠ start) :
    (march n u' b).2.1.length ≤ (march n c a').2.1.length := by
  cases a' with
  | none => exact (hn u).elim
  | some z =>
    have ne : s c.1 ≠ start := by rw [u.2.child]; simp [out,start]
    have := h.left_le ne
    rw [march_length,march_length]
    simp only [Option.isSome_some,if_true]
    split <;> omega

theorem Walking.next {b' : Option Slab} (h : Walking B s n i j c u') (sm : Peel.Short n B.R)
    (ne : c.1 ≠ u'.1) (x : c.1 ∉ logSet u') (y : u'.1 ∉ logSet c)
    (r : StepsAt B s c.1 a') (w : StepsAt B s u'.1 b') :
    Walking B s n i j (march n c a') (march n u' b') :=
  ⟨h.left.march sm r,h.right.march sm w,
    (disjoint_insert_left.mpr ⟨fun a => (mem_insert.mp a).elim ne x,
      disjoint_insert_right.mpr ⟨y,h.apart⟩⟩).mono (log_march _ _ r) (log_march _ _ w),
    h.next_le r _,h.swap.next_le w _⟩

end
end GM.Search

