import GMP.Near.Micro.Boundary

/-!
# Correcting the comparison with an unstored query

Only the two neighbors of the compressed insertion point are
read. If one is on the wrong side, its leading difference is
unmarked. Every stored key in that prefix interval is then on
the same side, so rounding to one endpoint gives the exact rank.
-/

namespace GMP.Near.Micro

def trim (c r : ℕ) := c/r*r
def raise (c r : ℕ) := (c/r+1)*r

def scale (n m x y : ℕ) := radix n (m%(peak n x y*2))

def adjust (n a m x k l r : ℕ) :=
  if 0 < k ∧ x ≤ l then trim (short n m l) (scale n m x l)
  else if k < a ∧ r < x then raise (short n m r) (scale n m r x)
  else short n m x

variable {n a m d x y i j k : ℕ} {v : ℕ → ℕ}

theorem scale_eq (s : Split x y d) (lt : d < n) (m : ℕ) :
    scale n m x y = radix (d+1) m := by
  rw [scale,s.peak lt,← Nat.pow_succ]
  exact radix_mod lt _

theorem raise_le (le : d ≤ n) (m y : ℕ) :
    raise (short n m y) (radix d m) ≤ radix n m := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [raise,short_div,radix_join,Nat.mul_comm]
  exact Nat.mul_le_mul_left _ (short_lt _ _ _)

def compact (n m : ℕ) (v : ℕ → ℕ) (i : ℕ) := short n m (v i)

theorem Index.from_left (h : Index n a m v) (hi : i < a) (fit : x < 2^n)
    (above : x ≤ v i) (wrong : short n m (v i) < short n m x) :
    let t := trim (short n m (v i)) (scale n m x (v i))
    t < radix n m ∧ ∀ j < a, (v j < x ↔ short n m (v j) < t) := by
  have lt := lt_of_le_of_ne above (fun e => wrong.ne (congrArg (short n m) e.symm))
  obtain ⟨d,low,sp⟩ := Split.exists fit (h.fit i hi) lt.ne
  have empty : digit m d ≠ 1 := fun yes => wrong.not_ge (sp.short_lt low yes lt).le
  simp only [scale_eq sp low,trim]
  refine ⟨(Nat.div_mul_le_self _ _).trans_lt (short_lt _ _ _),?_⟩
  intro j hj
  exact (h.above hi hj sp lt empty).trans
    ((h.prefix hj hi low).trans (Nat.div_lt_iff_lt_mul (radix_pos _ _)))

theorem Index.from_right (h : Index n a m v) (hi : i < a) (fit : x < 2^n)
    (below : v i < x) (wrong : short n m x ≤ short n m (v i)) :
    let t := raise (short n m (v i)) (scale n m (v i) x)
    t ≤ radix n m ∧ ∀ j < a, (v j < x ↔ short n m (v j) < t) := by
  obtain ⟨d,low,sp⟩ := Split.exists (h.fit i hi) fit below.ne
  have empty : digit m d ≠ 1 := fun yes => wrong.not_gt (sp.short_lt low yes below)
  simp only [scale_eq sp low]
  refine ⟨raise_le low _ _,?_⟩
  intro j hj
  have eq := not_congr (h.prefix hi hj low)
  rw [not_lt,not_lt] at eq
  exact (h.below hi hj sp below empty).trans
    (eq.trans (Nat.lt_succ_iff.symm.trans (Nat.div_lt_iff_lt_mul (radix_pos _ _))))

end GMP.Near.Micro
