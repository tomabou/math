import FastLDMI.MM.Tasks

/-!
A finite bank of multiplication seeds, for products with a variable
inner dimension. A fixed number of scalar index multiplications suffices
to compare dimensions with every rational threshold. No real logarithm,
root, or rounding is used at run time. The thresholds compare powers of
array lengths only. They carry no information about field entries.
-/

namespace FastLDMI.MM

structure Bank where
  steps : ℕ
  pos : 0 < steps
  seeds : Fin (steps+1) → Seed

namespace Bank

/-- Read the loop counter and branch, returning one in the base case.
Otherwise decrement, call, bind and multiply. -/
def repeated (x : ℕ) : ℕ → Result ℕ
  | 0 => ⟨1,1+1+1⟩
  | a+1 =>
    let u := repeated x a
    ⟨x * u.value,1+1+1+1+u.cost+1+1⟩

theorem repeated_eq (x a : ℕ) : repeated x a = ⟨x^a,3+6*a⟩ := by
  induction a with
  | zero => simp [repeated]
  | succ a ih =>
    rw [repeated,ih,pow_succ']
    congr 1
    dsimp
    omega

/-- Test thresholds in increasing order. Return the last index if the
previous tests all failed. Count the stop test, comparison, branch,
threshold multiplication, recursive control and index increment. -/
def seek : (r : ℕ) → ℕ → ℕ → ℕ → Result (Fin (r+1))
  | 0, _, _, _ => ⟨0,1+1+1⟩
  | r+1, L, B, N =>
    if L ≤ B then ⟨0,1+1+1+1+1⟩
    else
      let z := seek r L (B*N) N
      ⟨z.value.succ,1+1+1+1+1+1+1+z.cost+1+1⟩

theorem seek_cost (r L B N : ℕ) : (seek r L B N).cost ≤ 5 + 9*r := by
  induction r generalizing B with
  | zero => simp [seek]
  | succ r ih =>
    rw [seek]
    split
    · simp
    · specialize ih (B*N)
      dsimp
      omega

theorem seek_spec (r L B N : ℕ) (cap : L ≤ B*N^r) :
    let j := (seek r L B N).value.val
    L ≤ B*N^j ∧ (0 < j → B*N^(j-1) < L) := by
  induction r generalizing B with
  | zero =>
    change L ≤ B*N^0 ∧ (0 < 0 → B*N^(0-1) < L)
    exact ⟨cap,by simp⟩
  | succ r ih =>
    rw [seek]
    split
    · rename_i h
      simp [h]
    · rename_i h
      rw [pow_succ',← Nat.mul_assoc] at cap
      obtain ⟨ha,hb⟩ := ih (B*N) cap
      let i := (seek r L (B*N) N).value.val
      change L ≤ B*N^(i+1) ∧ (0 < i+1 → B*N^((i+1)-1) < L)
      refine ⟨by rw [pow_succ',← Nat.mul_assoc]; exact ha,fun _ => ?_⟩
      rw [Nat.add_sub_cancel]
      by_cases hi : i = 0
      · simpa [hi] using (show B < L from Nat.lt_of_not_ge h)
      have g : B*N*N^(i-1) < L := hb (Nat.pos_of_ne_zero hi)
      rw [Nat.mul_assoc, ← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hi)] at g
      exact g

/-- Read the two dimensions and the fixed grid length. Form twice the
grid length, bind the powered thresholds, then scan the grid. -/
def choose (r N k : ℕ) : Result (Fin (r+1)) :=
  let a := repeated k (2*r)
  let b := repeated N r
  let z := seek r a.value b.value N
  ⟨z.value,3+1+a.cost+1+b.cost+1+z.cost⟩

theorem choose_cost (r N k : ℕ) : (choose r N k).cost ≤ 17 + 27*r := by
  have h := seek_cost r (k^(2*r)) (N^r) N
  simp only [choose,repeated_eq]
  omega

theorem choose_spec (r N k : ℕ) (hk : k ≤ N) :
    let j := (choose r N k).value.val
    k^(2*r) ≤ N^(r+j) ∧ (0 < j → N^(r+(j-1)) < k^(2*r)) := by
  have cap : k^(2*r) ≤ N^r * N^r := by
    rw [← pow_add,← two_mul]
    exact Nat.pow_le_pow_left hk _
  simp only [choose,repeated_eq,pow_add]
  exact seek_spec _ _ _ _ cap

variable {F : Type} [Field F] {m n k : ℕ}

/-- Look up the selected seed once. The two inputs are stored by
reference. The product call includes all coefficient conversion. -/
def run (b : Bank) (N : ℕ) (X : Mat F m k) (Y : Mat F k n) : Result (Mat F m n) :=
  let d := choose b.steps N k
  let z := (b.seeds d.value).run N X Y
  ⟨z.value,d.cost+1+1+1+z.cost⟩

def time (b : Bank) (F : Type) [Field F] (N m n k : ℕ) : ℕ :=
  let d := choose b.steps N k
  d.cost+3 + (b.seeds d.value).work F N m n k

theorem run_cost (b : Bank) (N : ℕ) (X : Mat F m k) (Y : Mat F k n) :
    (b.run N X Y).cost = b.time F N m n k := by
  simp only [run,time,Seed.run_eq]

def Good (b : Bank) : Prop :=
  ∀ {F : Type} [Field F] {N m n k : ℕ}, 0 < N → m ≤ N → n ≤ N → k ≤ N →
    ∀ (X : Schur.Rect F m k) (Y : Schur.Rect F k n),
      Matrix.of (b.run N X Y).value = X * Y

def task (b : Bank) (N : ℕ) : Scaling.Task (Inputs F m n k) (Mat F m n) :=
  fun x y t => b.run N x.1 x.2 = ⟨y,t⟩

theorem deterministic (b : Bank) (N : ℕ) :
    Scaling.Task.Deterministic (task (F := F) (m := m) (n := n) (k := k) b N) :=
  fun h g => Result.mk.inj (h.symm.trans g)

theorem total (b : Bank) (N : ℕ) (x : Inputs F m n k) :
    ∃ y t, b.task N x y t ∧ t = b.time F N m n k :=
  ⟨(b.run N x.1 x.2).value,(b.run N x.1 x.2).cost,rfl,b.run_cost _ _ _⟩

end Bank
end FastLDMI.MM
