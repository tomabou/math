import NR53.Buckets
import NR53.ScanIds

/-! Linear stable counting sort. The first scan writes the number of equal predecessors and the histogram. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Nested.Seats
open Finset
variable {n m i j k r t : ℕ} {f : Mem ℕ}

abbrev Pair := Mem ℕ × Mem ℕ

def counts (f : Mem ℕ) :=
  scan (((fun _ => 0),(fun _ => 0)) : Pair)
    (fun i a => (store a.1 (f i) (a.1 (f i)+1),store a.2 i (a.1 (f i))))

def starts (c : Mem ℕ) :=
  scan ((0,fun _ => 0) : ℕ × Mem ℕ) (fun i a => (a.1+c i,store a.2 i a.1))

def low (f : Mem ℕ) (n k : ℕ) := ((range n).filter fun i => f i < k).card
def freq (f : Mem ℕ) (n k : ℕ) := ((range n).filter fun i => f i = k).card

theorem hist (f : Mem ℕ) (n k : ℕ) : (counts f n).1 k = freq f n k := by
  induction n with
  | zero => simp [counts,scan,freq]
  | succ n ih =>
    change store (counts f n).1 (f n) ((counts f n).1 (f n)+1) k = _
    by_cases t : f n = k
    · rw [t,store_same,ih]
      simp [freq,range_add_one,filter_insert,t]
    · rw [store_other _ _ (Ne.symm t),ih]
      simp [freq,range_add_one,filter_insert,t]

theorem earlier (u : i < n) : (counts f n).2 i = freq f i (f i) := by
  induction n with
  | zero => omega
  | succ n ih =>
    change store (counts f n).2 n ((counts f n).1 (f n)) i = _
    by_cases h : i = n
    · rw [h,store_same,hist]
    · rw [store_other _ _ h,ih (by omega)]

theorem low_next (f : Mem ℕ) (n k : ℕ) :
    low f n (k+1) = low f n k + freq f n k := by
  let a := (range n).filter (fun i => f i < k)
  let b := (range n).filter (fun i => f i = k)
  have h : Disjoint a b := by
    refine disjoint_left.mpr ?_
    intro i g e
    exact (mem_filter.mp g).2.ne (mem_filter.mp e).2
  have u : (range n).filter (fun i => f i < k+1) = a ∪ b := by
    ext i
    simp only [a,b,mem_filter,mem_union,mem_range]
    omega
  exact (congrArg Finset.card u).trans (card_union_of_disjoint h)

theorem total (f : Mem ℕ) (n k : ℕ) :
    (starts (counts f n).1 k).1 = low f n k := by
  induction k with
  | zero => simp [starts,scan,low]
  | succ k ih =>
    change (starts (counts f n).1 k).1 + (counts f n).1 k = _
    rw [ih,hist,low_next]

theorem prefix_at (u : k < m) :
    (starts (counts f n).1 m).2 k = low f n k := by
  induction m with
  | zero => omega
  | succ m ih =>
    let a := starts (counts f n).1 m
    change store a.2 m a.1 k = _
    by_cases h : k = m
    · rw [h,store_same]; exact total _ _ _
    · rw [store_other _ _ h]
      exact ih (by omega)

/-! Stable sorted positions as single-axis addresses. Equal keys retain their original order. -/
section

abbrev Layout := ℕ × Mem ℕ × Mem ℕ

def places (f : Mem ℕ) (n m : ℕ) :=
  let c := counts f n
  let l := starts c.1 (m+1)
  tab 0 n (fun i => l.2 (f i) + c.2 i)

def arrange (n m : ℕ) (f : Mem ℕ) : Layout :=
  let c := counts f n
  let l := starts c.1 (m+1)
  let p := places f n m
  (l.2 m,p,bucket p (fun _ => true) n)

theorem before (f : Mem ℕ) (n m : ℕ) : (arrange n m f).1 = low f n m :=
  prefix_at (Nat.lt_succ_self _)

theorem placed (u : i < n) (w : f i ≤ m) :
    places f n m i = low f n (f i) + freq f i (f i) := by
  rw [places,tab_in _ _ u,prefix_at (Nat.lt_succ_of_le w),earlier u]

theorem low_mono (f : Mem ℕ) (n : ℕ) {a b : ℕ} (w : a ≤ b) :
    low f n a ≤ low f n b := by
  apply card_le_card
  intro i e
  have y := mem_filter.mp e
  exact mem_filter.mpr ⟨y.1,y.2.trans_le w⟩

theorem freq_more (f : Mem ℕ) (u : i < j) :
    freq f i (f i) < freq f j (f i) := by
  apply card_lt_card
  constructor
  · exact filter_subset_filter _ (range_mono u.le)
  · intro h
    have e := h (mem_filter.mpr ⟨mem_range.mpr u,rfl⟩)
    exact (lt_irrefl i) (mem_range.mp (mem_filter.mp e).1)

variable (h : ∀ i < n, f i ≤ m)
include h

theorem below (a : i < n) :
    places f n m i < low f n (f i+1) := by
  rw [placed a (h _ a),low_next]
  exact Nat.add_lt_add_left (freq_more f a) _

theorem bounded (a : i < n) : places f n m i < n :=
  (below h a).trans_le (by
    simpa [low] using (card_le_card (filter_subset (fun j => f j < f i+1) (range n))))

theorem key_lt (a : i < n) (b : j < n) (v : f i < f j) :
    places f n m i < places f n m j := by
  rw [placed b (h _ b)]
  exact (below h a).trans_le ((low_mono f n v).trans (Nat.le_add_right _ _))

theorem stable (b : j < n) (v : i < j) (e : f i = f j) :
    places f n m i < places f n m j := by
  have a := v.trans b
  rw [placed a (h _ a),placed b (h _ b),← e]
  exact Nat.add_lt_add_left (freq_more f v) _

theorem unique (a : i < n) (b : j < n) (e : places f n m i = places f n m j) :
    i = j := by
  rcases lt_trichotomy (f i) (f j) with z|z|z
  · exact ((key_lt h a b z).ne e).elim
  · rcases lt_trichotomy i j with v|v|v
    · exact ((stable h b v z).ne e).elim
    · exact v
    · exact ((stable h a v z.symm).ne e.symm).elim
  · exact ((key_lt h b a z).ne e.symm).elim

theorem inverse (a : i < n) :
    (arrange n m f).2.2 (places f n m i) = i+1 := by
  rcases bucket_good (places f n m) (fun _ => true) n (places f n m i) with
    ⟨_,w⟩|⟨j,b,_,e,w⟩
  · exact (w i a rfl rfl).elim
  · exact (unique h b a e) ▸ w

theorem before_iff (a : i < n) (k : ℕ) :
    places f n m i < low f n k ↔ f i < k := by
  constructor
  · intro v
    rw [placed a (h _ a)] at v
    exact lt_of_not_ge fun e =>
      v.not_ge ((low_mono f n e).trans (Nat.le_add_right _ _))
  · intro v
    exact (below h a).trans_le (low_mono f n v)

theorem cover (a : i < n) : ∃ j < n, places f n m j = i := by
  let p := fun j : Fin n => (⟨_,bounded h j.isLt⟩ : Fin n)
  have u : Function.Injective p := fun _ _ v =>
    Fin.ext (unique h (Fin.isLt _) (Fin.isLt _) (congrArg Fin.val v))
  obtain ⟨j,e⟩ := (Finite.surjective_of_injective u) ⟨i,a⟩
  exact ⟨j,j.isLt,congrArg Fin.val e⟩

end

end NR53.Nested.Seats
