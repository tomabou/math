import Rank2.UniformMM.Builder
import Mathlib.Algebra.BigOperators.Fin

/-! Enumeration by an integer counter, including each signed coefficient
and its actual linear combination. -/
set_option autoImplicit false

namespace Rank2.UniformMM.Emission

variable {A : Shape} {n c L : ℕ}

def repeatAdd (p : Emit A .num) : ℕ → Emit A .num
  | 0 => zero.charge 1
  | l+1 => (op .add p (repeatAdd p l)).charge 2

def times (z : ℤ) (p : Emit A .num) : Emit A .num :=
  let s := repeatAdd p z.natAbs
  if z < 0 then (op .sub zero s).charge (p.work+2) else s.charge (p.work+2)

/-- A prefix of the ordered list of summands. Cost includes the branch,
    predecessor and emission of each loop index. -/
def fold (f : Fin n → Emit A .num) : (l : ℕ) → l ≤ n → Emit A .num
  | 0, _ => zero.charge 1
  | l+1, hl => (op .add (fold f l (Nat.le_of_succ_le hl)) (f ⟨l,hl⟩)).charge 3

def sum (f : Fin n → Emit A .num) := fold f n le_rfl

@[simp] theorem repeatAdd_code (p : Emit A .num) (l : ℕ) :
    (repeatAdd p l).code = Code.timesNat p.code l := by
  induction l with
  | zero => rfl
  | succ l ih =>
    simp only [repeatAdd, Code.timesNat, Code.add, code_charge, code_op, ih]

@[simp] theorem times_code (z : ℤ) (p : Emit A .num) :
    (times z p).code = Code.times z p.code := by
  unfold times Code.times
  split <;> simp only [code_charge, code_op, code_zero, repeatAdd_code, Code.sub]

theorem repeatAdd_work (p : Emit A .num) (l : ℕ) :
    (repeatAdd p l).work = (p.work+3)*l+2 := by
  induction l with
  | zero => simp [repeatAdd, zero, charge]
  | succ l ih => simp only [repeatAdd, op, charge, ih, Nat.mul_succ]; omega

theorem times_work {p : Emit A .num} {z : ℤ} (hp : p.work ≤ c) (hz : z.natAbs ≤ L) :
    (times z p).work ≤ (c+3)*L+c+6 := by
  have h := Nat.mul_le_mul (Nat.add_le_add_right hp 3) hz
  unfold times
  split <;> simp only [charge, op, repeatAdd_work, zero] <;> omega

theorem sum_work {f : Fin n → Emit A .num} (hf : ∀ i, (f i).work ≤ c) :
    (sum f).work ≤ (c+4)*n+2 := by
  have h (l : ℕ) (hl : l ≤ n) : (fold f l hl).work ≤ (c+4)*l+2 := by
    induction l with
    | zero => simp [fold, zero, charge]
    | succ l ih =>
      have ha := ih (Nat.le_of_succ_le hl)
      have hb := hf ⟨l,hl⟩
      simp only [fold, charge, op, Nat.mul_succ]
      omega
  exact h n le_rfl

variable {K : Type} [Field K] [DecidableEq K] {g : Gauge K} {x : A.w K}
  {w b : ℕ}

theorem sum_computes {d} {f : Fin n → Emit A .num} {u : Fin n → K}
    (hz : Computes g (.lit false) x 0 1 d b)
    (hf : ∀ i, Computes g (f i).code x (u i) w d b) :
    Computes g (sum f).code x (∑ i, u i) ((w+1)*n+1) d (b+n) := by
  have h (l : ℕ) (hl : l ≤ n) :
      Computes g (fold f l hl).code x (∑ i : Fin l, u (Fin.castLE hl i))
        ((w+1)*l+1) d (b+l) := by
    induction l with
    | zero => simpa [fold] using hz
    | succ l ih =>
      rw [Fin.sum_univ_castSucc, fold, code_charge, code_op]
      have hj := (hf ⟨l,hl⟩).weaken le_rfl (Nat.le_add_right b l)
      have hm := (ih (Nat.le_of_succ_le hl)).add hj
      exact hm.weaken (by rw [Nat.mul_succ]; omega) le_rfl
  exact h n le_rfl

theorem linear_computes {d} {f : Fin n → Emit A .num} {u : Fin n → K}
    (a : Fin n → ℤ) (ha : ∀ i, (a i).natAbs ≤ L)
    (hz : Computes g (.lit false) x 0 1 d b)
    (hf : ∀ i, Computes g (f i).code x (u i) w d b) :
    Computes g (sum fun i => times (a i) (f i)).code x (∑ i, (a i : K)*u i)
      (Code.linCost w L n) d (b+L+1+n) := by
  apply sum_computes (hz.weaken le_rfl (by omega))
  intro i
  rw [times_code]
  exact Code.times_computes _ (hf i) (ha i)

end Rank2.UniformMM.Emission
