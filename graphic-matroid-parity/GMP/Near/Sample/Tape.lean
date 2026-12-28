import GMP.Near.Fork
import GMP.Near.Radix.Position

/-!
# Sorted occurrences and uniform samples

Every G-th occurrence in the global order is sampled, independently
of rectangle boundaries. Each gap with no sample has at most G
occurrences, even if many marks have the same rank.
-/

namespace GMP.Near.Sample

open GMP.Cost GMP.Cluster GMP.Reduction.ArrayCode

abbrev Token := ℕ × ℕ
abbrev Tape := Array Token

def item (t : Tape) (i : ℕ) := t[i]?.getD (0,0)

def Step (a b : Token) := a.1 < b.1 ∨ a.1 = b.1 ∧ a.2 ≤ b.2

def Fits (R N : ℕ) (t : Tape) := ∀ i < t.size, (item t i).1 < R ∧ Valid N (item t i).2

structure Ordered (R N : ℕ) (t : Tape) : Prop where
  fit : Fits R N t
  order : ∀ i j, i ≤ j → j < t.size → Step (item t i) (item t j)

def count (L G : ℕ) := (L+G-1)/G

def sample (t : Tape) (G j : ℕ) := item t (j*G)

def marked (t : Tape) (G r e : ℕ) :=
  ∃ j < count t.size G, sample t G j = (r,e)

def Convex (P : ℕ → Prop) := ∀ {i j x}, P i → P j → i ≤ x → x ≤ j → P x

def Few (t : Tape) (r : ℕ) (P : ℕ → Prop) (b : ℕ) :=
  ∀ S : Finset ℕ, (∀ i ∈ S, i < t.size ∧ (item t i).1 = r ∧ P (item t i).2) → S.card ≤ b

variable {R N i j u L G r e f : ℕ} {t : Tape} {P Q : ℕ → Prop} {a b c : Token}

theorem count_iff (pos : 0 < G) : j < count L G ↔ j*G < L := by
  unfold count
  rw [Nat.lt_div_iff_mul_lt pos]
  omega

theorem count_le (L : ℕ) (pos : 0 < G) : count L G ≤ L/G+1 := by
  by_contra! lt
  have bad := (count_iff pos).mp lt
  rw [Nat.succ_mul] at bad
  have eq := Nat.div_add_mod L G
  rw [Nat.mul_comm G] at eq
  have := Nat.mod_lt L pos
  omega

theorem Step.between (l : Step a b) (h : Step b c) (eq : a.1 = c.1) :
    b.1 = a.1 ∧ a.2 ≤ b.2 ∧ b.2 ≤ c.2 := by
  unfold Step at *
  omega

theorem Step.antisymm (l : Step a b) (r : Step b a) : a = b := by
  unfold Step at *
  exact Prod.ext (by omega) (by omega)

theorem Ordered.sample_order (h : Ordered R N t) (pos : 0 < G)
    (le : i ≤ j) (hj : j < count t.size G) : Step (sample t G i) (sample t G j) :=
  h.order _ _ (Nat.mul_le_mul_right _ le) ((count_iff pos).mp hj)

theorem Ordered.sample_valid (h : Ordered R N t) (pos : 0 < G) (hj : j < count t.size G) :
    (sample t G j).1 < R ∧ Valid N (sample t G j).2 := h.fit _ ((count_iff pos).mp hj)

theorem Ordered.between (h : Ordered R N t) (pos : 0 < G)
    (hj : j < count t.size G) (le : i ≤ u) (ge : u ≤ j)
    (eq : (sample t G i).1 = (sample t G j).1) :
    (sample t G u).1 = (sample t G i).1 ∧
      (sample t G i).2 ≤ (sample t G u).2 ∧ (sample t G u).2 ≤ (sample t G j).2 :=
  (h.sample_order pos le (ge.trans_lt hj)).between (h.sample_order pos ge hj) eq

theorem Ordered.lt (h : Ordered R N t) (pos : 0 < G) (hi : i < count t.size G)
    (eq : (sample t G i).1 = (sample t G j).1)
    (lt : (sample t G i).2 < (sample t G j).2) : i < j := by
  by_contra! rev
  rcases h.sample_order pos rev hi with left|⟨_,right⟩
  · exact left.ne eq.symm
  exact lt.not_ge right

theorem Ordered.cover (h : Ordered R N t) (pos : 0 < G) (_hi : i ≤ j) (hj : j < t.size)
    (eq : (item t i).1 = (item t j).1) (far : i+G ≤ j) :
    ∃ x, marked t G (item t i).1 x ∧ (item t i).2 ≤ x ∧ x ≤ (item t j).2 := by
  let k := i/G+1
  have hi' : i ≤ k*G := (Nat.lt_mul_div_succ i pos).le.trans_eq (Nat.mul_comm ..)
  have hj' : k*G ≤ j := by
    rw [show k = i/G+1 from rfl,Nat.succ_mul]
    exact (Nat.add_le_add_right (Nat.div_mul_le_self _ _) _).trans far
  obtain ⟨owner,lo,up⟩ :=
    (h.order i _ hi' (hj'.trans_lt hj)).between (h.order _ j hj' hj) eq
  exact ⟨(sample t G k).2,⟨k,(count_iff pos).mpr (hj'.trans_lt hj),Prod.ext owner rfl⟩,lo,up⟩

theorem Ordered.few (h : Ordered R N t) (pos : 0 < G) (convex : Convex P)
    (none : ∀ x, marked t G r x → ¬ P x) : Few t r P G := by
  classical
  intro S sub
  by_cases empty : S = ∅
  · simp [empty]
  have ne := Finset.nonempty_iff_ne_empty.mpr empty
  let i := S.min' ne
  have first : i ∈ S := Finset.min'_mem _ ne
  obtain ⟨_,left,p⟩ := sub _ first
  have range : S ⊆ Finset.Ico i (i+G) := by
    intro j hj
    obtain ⟨fit,right,q⟩ := sub _ hj
    have le : i ≤ j := Finset.min'_le _ _ hj
    refine Finset.mem_Ico.mpr ⟨le,?_⟩
    by_contra! far
    obtain ⟨x,hit,l,u⟩ := h.cover pos le fit (left.trans right.symm) far
    exact none x (left ▸ hit) (convex p q l u)
  exact (Finset.card_le_card range).trans_eq (by simp)

theorem Few.union {x y : ℕ} (a : Few t r P x) (b : Few t r Q y) :
    Few t r (fun e => P e ∨ Q e) (x+y) := by
  classical
  intro S h
  let A := S.filter (fun i => P (item t i).2)
  let B := S.filter (fun i => Q (item t i).2)
  have cover : S ⊆ A ∪ B := by
    intro i hi
    rw [Finset.mem_union]
    exact (h i hi).2.2.imp (fun p => Finset.mem_filter.mpr ⟨hi,p⟩)
      (fun q => Finset.mem_filter.mpr ⟨hi,q⟩)
  have first : A.card ≤ x := a A (by
    intro i hi
    obtain ⟨mem,q⟩ := Finset.mem_filter.mp hi
    exact ⟨(h _ mem).1,(h _ mem).2.1,q⟩)
  have second : B.card ≤ y := b B (by
    intro i hi
    obtain ⟨mem,q⟩ := Finset.mem_filter.mp hi
    exact ⟨(h _ mem).1,(h _ mem).2.1,q⟩)
  exact (Finset.card_le_card cover).trans
    ((Finset.card_union_le A B).trans (Nat.add_le_add first second))

end GMP.Near.Sample
