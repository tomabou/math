import GMP.Near.Micro.Prefix

/-!
# Strict predecessor counts, retaining every repetition
-/

namespace GMP.Near.Micro

structure Boundary (a : ℕ) (v : ℕ → ℕ) (x k : ℕ) : Prop where
  le : k ≤ a
  cut : ∀ j < a, j < k ↔ v j < x

def tally (a : ℕ) (v : ℕ → ℕ) (x : ℕ) :=
  sweep (fun i k => if v i < x then i+1 else k) 0 a

variable {n a x y i j k l : ℕ} {v u : ℕ → ℕ}

theorem Boundary.unique (h : Boundary a v x k) (g : Boundary a v x l) : k = l := by
  by_contra ne
  rcases lt_or_gt_of_ne ne with lt|gt
  · have hi := lt.trans_le g.le
    exact lt_irrefl k ((h.cut k hi).mpr ((g.cut k hi).mp lt))
  have hi := gt.trans_le h.le
  exact lt_irrefl l ((g.cut l hi).mpr ((h.cut l hi).mp gt))

theorem Boundary.congr (h : Boundary a u y k) (eq : ∀ j < a, v j < x ↔ u j < y) :
    Boundary a v x k :=
  ⟨h.le,fun j hj => (h.cut j hj).trans (eq j hj).symm⟩

theorem Boundary.left (h : Boundary a v x k) (pos : 0 < k) : v (k-1) < x :=
  have low := Nat.sub_lt pos (by decide : 0 < 1)
  (h.cut _ (low.trans_le h.le)).mp low

theorem Boundary.right (h : Boundary a v x k) (lt : k < a) : x ≤ v k :=
  le_of_not_gt (fun below => Nat.lt_irrefl _ ((h.cut k lt).mpr below))

theorem Keys.boundary (h : Keys n a v) (le : k ≤ a)
    (lo : 0 < k → v (k-1) < x) (hi : k < a → x ≤ v k) :
    Boundary a v x k := by
  refine ⟨le,?_⟩
  intro j hj
  constructor
  · intro lt
    exact (h.sorted j (k-1) (by omega) (by omega)).trans_lt (lo (by omega))
  intro lt
  by_contra! ge
  exact lt.not_ge ((hi (ge.trans_lt hj)).trans (h.sorted k j ge hj))

theorem tally_spec (x : ℕ) (order : ∀ i j, i ≤ j → j < a → v i ≤ v j) :
    Boundary a v x (tally a v x) := by
  induction a with
  | zero => exact ⟨le_rfl,by simp⟩
  | succ a ih =>
    have prev := ih (fun i j le lt => order i j le (Nat.lt_succ_of_lt lt))
    change Boundary _ _ _ (if v a < x then a+1 else tally a v x)
    split
    next yes =>
      refine ⟨le_rfl,?_⟩
      intro j hj
      exact iff_of_true hj ((order j a (Nat.le_of_lt_succ hj) (Nat.lt_succ_self _)).trans_lt yes)
    next no =>
      refine ⟨prev.le.trans (Nat.le_succ _),?_⟩
      intro j hj
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with eq|lt
      · subst j
        exact iff_of_false prev.le.not_gt no
      exact prev.cut j lt

end GMP.Near.Micro
