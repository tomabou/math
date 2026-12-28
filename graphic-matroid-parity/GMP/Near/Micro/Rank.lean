import GMP.Near.Micro.Adjust

/-!
# Correctness of the two-lookup predecessor algorithm
-/

namespace GMP.Near.Micro

variable {n a m x l r k : ℕ} {v : ℕ → ℕ}

theorem Index.adjust (h : Index n a m v) (fit : x < 2^n)
    (start : Boundary a (compact n m v) (short n m x) k)
    (prev : 0 < k → l = v (k-1)) (next : k < a → r = v k) :
    let t := Micro.adjust n a m x k l r
    t ≤ radix n m ∧ (∀ j < a, v j < x ↔ compact n m v j < t) := by
  unfold Micro.adjust
  dsimp only
  split
  next wrong =>
    obtain ⟨pos,le⟩ := wrong
    rw [prev pos] at le ⊢
    have low := (Nat.sub_lt pos (by decide : 0 < 1)).trans_le start.le
    obtain ⟨bound,between⟩ := h.from_left low fit le (start.left pos)
    exact ⟨bound.le,between⟩
  next first =>
    split
    next wrong =>
      obtain ⟨low,lt⟩ := wrong
      rw [next low] at lt ⊢
      exact h.from_right low fit lt (start.right low)
    next second =>
      have left (pos : 0 < k) : v (k-1) < x := by
        rw [← prev pos]
        exact lt_of_not_ge fun ge => first ⟨pos,ge⟩
      have right (low : k < a) : x ≤ v k := by
        rw [← next low]
        exact le_of_not_gt fun gt => second ⟨low,gt⟩
      have ok := h.boundary start.le left right
      exact ⟨(short_lt _ _ _).le,fun j hj => (ok.cut j hj).symm.trans (start.cut j hj)⟩

def select (n a m x : ℕ) (v read : ℕ → ℕ) :=
  let k := read (short n m x)
  let t := adjust n a m x k (v (k-1)) (v k)
  read t

def Lookup (n a m : ℕ) (v read : ℕ → ℕ) :=
  ∀ t ≤ radix n m, Boundary a (compact n m v) t (read t)

theorem Index.rank (h : Index n a m v) (fit : x < 2^n) {read : ℕ → ℕ}
    (table : Lookup n a m v read) : Boundary a v x (select n a m x v read) := by
  have first := table (short n m x) (short_lt n m x).le
  obtain ⟨safe,eq⟩ := h.adjust fit first (fun _ => rfl) (fun _ => rfl)
  exact (table _ safe).congr eq

theorem Index.tally (h : Index n a m v) :
    Lookup n a m v (tally a (compact n m v)) :=
  fun x _ => tally_spec x (fun _ _ => h.nondec)

end GMP.Near.Micro
