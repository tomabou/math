import NR15.Tier.Stamp

/-!
Exact Hamming distance at a threshold. The word array is padded to a
square with constants. Only the unequal blocks have to be inspected.
-/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Compare
open NR53 NR15.Tier.Stream Finset

def item (a : Grid Bool) (i j k : ℕ) := if a i k = a j k then 0 else 1

def dist (a : Grid Bool) (b i j : ℕ) := ∑ k ∈ range (b*b), item a i j k

def part (a : Grid Bool) (b i j l : ℕ) :=
  NR53.scan 0 (fun z s => s + item a i j (l*b+z)) b

theorem part_eq (a : Grid Bool) (b i j l : ℕ) :
    part a b i j l = ∑ z ∈ range b, item a i j (l*b+z) := by
  unfold part
  generalize l*b = d
  induction b with
  | zero => simp [NR53.scan]
  | succ b ih => rw [NR53.scan,ih,sum_range_succ]

theorem total (a : Grid Bool) (b i j : ℕ) :
    dist a b i j = ∑ l ∈ range b, part a b i j l := by
  suffices h : ∀ x, ∑ k ∈ range (x*b), item a i j k = ∑ l ∈ range x, part a b i j l from h b
  intro x
  induction x with
  | zero => simp
  | succ x ih =>
    rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ,part_eq]

theorem part_zero (a : Grid Bool) (b i j l : ℕ) :
    part a b i j l = 0 ↔ ∀ z < b, a i (l*b+z) = a j (l*b+z) := by
  rw [part_eq,Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  simp [item]

def mismatch (A : Grid ℕ) (b i j : ℕ) :=
  tab false b (fun l => decide (A l i ≠ A l j))

def blocks (A : Grid ℕ) (b i j : ℕ) := index (mismatch A b i j) b

def value (a : Grid Bool) (b i j : ℕ) (w : Index) :=
  NR53.scan 0 (fun k d => d + part a b i j (w.2.1 k))

def capped (a : Grid Bool) (A : Grid ℕ) (b i j t : ℕ) :=
  let w := blocks A b i j
  if w.1 ≤ t then value a b i j w (min w.1 t) else t+1

variable {b i j n : ℕ} {a : Grid Bool} (p : i < n) (q : j < n)

include p q in
theorem mismatch_eq {l : ℕ} (r : l < b) :
    mismatch (names a n b) b i j l = true ↔ part a b i j l ≠ 0 := by
  rw [mismatch,tab_in _ _ r,decide_eq_true_eq,Ne,names_iff _ _ _ p q r,Ne,part_zero]

theorem value_eq (a : Grid Bool) (b i j : ℕ) (w : Index) (t : ℕ) :
    value a b i j w t = ∑ k ∈ range t, part a b i j (w.2.1 k) := by
  induction t with
  | zero => simp [value,NR53.scan]
  | succ t ih => rw [value,NR53.scan,sum_range_succ,← ih]; rfl

include p q in
theorem exact_value :
    let w := blocks (names a n b) b i j
    value a b i j w w.1 = dist a b i j ∧ w.1 ≤ dist a b i j := by
  let w := blocks (names a n b) b i j
  let v := mismatch (names a n b) b i j
  have h : Indexed v b w := indexed _ _
  have e : value a b i j w w.1 = dist a b i j := by
    rw [total,value_eq]
    have im : (range w.1).image w.2.1 = (range b).filter (fun z => v z) := by
      ext z
      simp only [mem_image,mem_range,mem_filter]
      constructor
      · rintro ⟨k,r,rfl⟩
        exact ⟨(h.lower _ r).1,(h.lower _ r).2.1⟩
      · rintro ⟨r,t⟩
        exact ⟨_,h.upper _ r t⟩
    have inj : Set.InjOn w.2.1 ↑(range w.1) := by
      intro k hk l hl e
      exact ((h.lower _ (mem_range.mp hk)).2.2.symm.trans
        (congrArg w.2.2 e)).trans (h.lower _ (mem_range.mp hl)).2.2
    rw [← sum_image inj,im]
    apply sum_subset (filter_subset _ _)
    intro z hz out
    by_contra e
    exact out (mem_filter.mpr ⟨hz,(mismatch_eq p q (mem_range.mp hz)).mpr e⟩)
  refine ⟨e,?_⟩
  change w.1 ≤ _
  rw [← e,value_eq]
  have le (k : ℕ) (r : k ∈ range w.1) : 1 ≤ part a b i j (w.2.1 k) := by
    have s := h.lower _ (mem_range.mp r)
    exact Nat.pos_of_ne_zero ((mismatch_eq p q s.1).mp s.2.1)
  simpa using sum_le_sum le

include p q in
theorem exact_cap (t : ℕ) :
    capped a (names a n b) b i j t = dist a b i j ∨
      t < capped a (names a n b) b i j t ∧ t < dist a b i j := by
  obtain ⟨e,l⟩ := exact_value (a := a) (b := b) p q
  unfold capped
  dsimp only
  split
  next h => exact Or.inl (by rw [min_eq_left h,e])
  next h => exact Or.inr ⟨Nat.lt_succ_self _,lt_of_lt_of_le (not_le.mp h) l⟩

end NR15.Tier.Compare
