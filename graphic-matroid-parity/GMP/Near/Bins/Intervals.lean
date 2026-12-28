import GMP.Near.Bins.Buckets

/-!
# Successive half-open intervals and their total size

The same bound accounts for the table of bins and the table
of reference lists. Empty intervals are permitted.
-/

namespace GMP.Near.Bins

open GMP.Cost GMP.Queries.Digit GMP.Near.Fixed

def interval {X : Type} (f : X × ℕ → ℕ) (z : X × ℕ) : Prefix.Span :=
  (f z,f (z.1,z.2+1))

def intervalFormula {X : Type} {f : X × ℕ → ℕ} (p : Formula Bit f) :
    Formula Bit (interval f) :=
  p.pair (Formula.save (Formula.add (Formula.pure .index (.snd .arg))
      (Formula.pure .index (.lit .index 1)))
    (Formula.focus (.pair (.fst (.fst .arg)) (.snd .arg)) p))

structure Intervals (n : ℕ) (f : ℕ → ℕ) (d : Prefix.Directory) : Prop where
  size : d.size = n
  zero : f 0 = 0
  mono : ∀ i j, i ≤ j → j ≤ n → f i ≤ f j
  cell : ∀ j, j < n → Prefix.span d j = (f j,f (j+1))

variable {n m : ℕ} {f : ℕ → ℕ} {d : Prefix.Directory} {E : Type}

theorem intervals_of_exact (h : Exact n (fun i => (f i,f (i+1))) d)
    (zero : f 0 = 0) (mono : ∀ i j, i ≤ j → j ≤ n → f i ≤ f j) :
    Intervals n f d := by
  refine ⟨h.size,zero,mono,?_⟩
  intro j hj
  rw [Prefix.span,h.cell j hj]
  rfl

theorem Intervals.listed (h : Intervals n f d) (W : Prefix.World E) (fit : f n ≤ W.count) :
    Prefix.Listed W d := by
  constructor
  intro j hj
  rw [h.size] at hj
  rw [h.cell j hj]
  exact ⟨h.mono _ _ (Nat.le_succ _) hj,(h.mono _ _ hj le_rfl).trans fit⟩

theorem Intervals.total_to (h : Intervals n f d) (hm : m ≤ n) :
    ∑ i ∈ Finset.range m, ((Prefix.span d i).2-(Prefix.span d i).1) = f m := by
  induction m with
  | zero => simp [h.zero]
  | succ m ih =>
    rw [Finset.sum_range_succ,ih (Nat.le_of_succ_le hm),h.cell m hm]
    exact Nat.add_sub_of_le (h.mono _ _ (Nat.le_succ _) hm)

theorem Intervals.mass (h : Intervals n f d) : Prefix.mass d = f n := by
  rw [Prefix.mass,h.size]
  exact h.total_to le_rfl

end GMP.Near.Bins
