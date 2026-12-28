import GMP.Near.Micro.Keys

/-!
# Comparing initial segments before and after extraction

The comparison is required only between two stored keys. The
query itself need not be a stored key.
-/

namespace GMP.Near.Micro

variable {n a m d i j x y : ℕ} {v : ℕ → ℕ}

theorem high_strict (h : high x d < high y d) : x < y :=
  lt_of_not_ge fun ge => h.not_ge (high_mono _ ge)

theorem Split.ordered (h : Split x y d) (lt : x < y) : high x d < high y d :=
  lt_of_le_of_ne (high_mono _ lt.le) h.2

theorem Index.strict (h : Index n a m v) (hi : i < a) (hj : j < a)
    (_le : d ≤ n) (lt : high (v i) d < high (v j) d) :
    short n m (v i)/radix d m < short n m (v j)/radix d m := by
  have xy := high_strict lt
  obtain ⟨t,small,s⟩ := Split.exists (h.fit i hi) (h.fit j hj) xy.ne
  have lo : d ≤ t := le_of_not_gt (fun low => lt.ne (high_later s.1 low))
  exact short_order small (h.selected _ _ hi hj _ s) s xy lo

theorem Index.prefix (h : Index n a m v) (hi : i < a) (hj : j < a) (le : d ≤ n) :
    high (v i) d < high (v j) d ↔
      short n m (v i)/radix d m < short n m (v j)/radix d m := by
  refine ⟨h.strict hi hj le,?_⟩
  intro lt
  rcases lt_trichotomy (high (v i) d) (high (v j) d) with cmp|eq|gt
  · exact cmp
  · exact (lt.ne (short_eq le eq m)).elim
  exact (lt.not_ge (h.strict hj hi le gt).le).elim

theorem Index.nondec (h : Index n a m v) (le : i ≤ j) (hj : j < a) :
    short n m (v i) ≤ short n m (v j) := by
  have e := h.prefix hj (le.trans_lt hj) (Nat.zero_le n)
  simp only [high_zero,show radix 0 m = 1 from rfl,Nat.div_one] at e
  exact le_of_not_gt fun gt => (h.sorted _ _ le hj).not_gt (e.mpr gt)

theorem Index.unmarked (h : Index n a m v) (hi : i < a) (hj : j < a)
    (empty : digit m d ≠ 1) (eq : high (v i) (d+1) = high (v j) (d+1)) :
    high (v i) d = high (v j) d :=
  by_contra fun ne => empty (h.selected i j hi hj d ⟨eq,ne⟩)

theorem Index.above (h : Index n a m v) (hi : i < a) (hj : j < a)
    (gap : Split x (v i) d) (lt : x < v i) (empty : digit m d ≠ 1) :
    v j < x ↔ high (v j) (d+1) < high (v i) (d+1) := by
  refine ⟨fun below => lt_of_le_of_ne (high_mono _ (below.trans lt).le) ?_,?_⟩
  · intro eq
    exact (gap.ordered lt).not_ge ((h.unmarked hj hi empty eq).ge.trans (high_mono _ below.le))
  rw [← gap.1]
  exact high_strict

theorem Index.below (h : Index n a m v) (hi : i < a) (hj : j < a)
    (gap : Split (v i) x d) (lt : v i < x) (empty : digit m d ≠ 1) :
    v j < x ↔ high (v j) (d+1) ≤ high (v i) (d+1) := by
  constructor
  · intro low
    rw [gap.1]
    exact high_mono _ low.le
  intro le
  rcases lt_or_eq_of_le le with cmp|eq
  · exact (high_strict cmp).trans lt
  apply high_strict (d := d)
  rw [h.unmarked hj hi empty eq]
  exact gap.ordered lt

end GMP.Near.Micro
