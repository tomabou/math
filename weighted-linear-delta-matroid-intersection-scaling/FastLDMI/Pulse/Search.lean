import FastLDMI.Pulse.Core

/-!
# Last true index by a sequence of doubling steps

The loop takes k as its structural fuel. It stops as soon as the power
of two exceeds k. At that point it tries the powers in descending order.
No logarithm, square root or bound on the answer is evaluated.
-/
namespace FastLDMI.Pulse
variable {k : ℕ} {p : Fin (k+1) → Pulse Bool} {d : Fin (k+1)}

def clamp (k j : ℕ) : Fin (k+1) := ⟨min j k, Nat.lt_succ_of_le (min_le_right _ _)⟩

def propose (p : Fin (k+1) → Pulse Bool) (size : ℕ) (x : Fin (k+1)) := do
  let i ← plus x.val size
  let y ← verified (P := fun z => z ≤ k) (low i k) (min_le_right _ _)
    fun z h => ref (⟨z,Nat.lt_succ_of_le h⟩ : Fin (k+1))
  let b ← p y
  test b (fun _ => ref y) (fun _ => ref x)

theorem propose_le {n : ℕ} (h : ∀ i, (p i).time ≤ n) (size : ℕ) (x : Fin (k+1)) :
    (propose p size x).time ≤ n+16 := by
  simp only [propose,bind_time,test_time,ref_time,ref_val,plus,low,ite_self,verified_val,verified_time]
  have r := h (clamp k (x.val+size)); unfold clamp at r; omega

theorem proposed (h : ∀ i, (p i).val ↔ i ≤ d)
    {size : ℕ} {x : Fin (k+1)} (u : x ≤ d) (l : d.val < x.val+(size+size)) :
    (propose p size x).val ≤ d ∧ d.val < (propose p size x).val.val+size := by
  simp only [propose,bind_val,test_val,ref_val,plus,h,verified_val,low]
  split <;> simp only [Fin.le_def] at * <;> omega

def advance (p : Fin (k+1) → Pulse Bool) : ℕ → ℕ → Pulse (Fin (k+1))
  | 0,_ => do
    let _ ← ref 0
    ref 0
  | f+1,size => do
    let _ ← minus (f+1) 1
    let b ← lt k size
    test b (fun _ => ref 0) (fun _ => do
      let step ← plus size size
      let x ← advance p f step
      propose p size x)

def greatest (p : Fin (k+1) → Pulse Bool) := advance p k 1

theorem advanced (h : ∀ i, (p i).val ↔ i ≤ d) (f size : ℕ)
    (l : k < size + f) (u : 0 < size) :
    (advance p f size).val ≤ d ∧ d.val < (advance p f size).val.val+size := by
  induction f generalizing size with
  | zero =>
    rw [advance]; simp only [bind_val,ref_val,Fin.val_zero,Fin.le_def]; omega
  | succ f ih =>
    rw [advance]
    simp only [bind_val,test_val,lt,ref_val,plus,decide_eq_true_eq]
    split
    · simp only [Fin.val_zero,Fin.le_def]; omega
    have r := ih (size+size) (by omega) (by omega)
    exact proposed h r.1 r.2

theorem greatest_val (h : ∀ i, (p i).val ↔ i ≤ d) : (greatest p).val = d := by
  obtain ⟨a,b⟩ := advanced h k 1 (by omega) (by decide)
  exact le_antisymm a (Fin.le_def.mpr (Nat.le_of_lt_succ b))

theorem advance_le {n : ℕ} (h : ∀ i, (p i).time ≤ n) (r : ℕ) (f size : ℕ)
    (u : k < size*2^r) : (advance p f size).time ≤ 16 + r*(n+40) := by
  induction r generalizing f size with
  | zero =>
    simp only [pow_zero,mul_one] at u
    cases f <;> rw [advance] <;>
      simp [minus,lt,test_time,u]
  | succ r ih =>
    cases f with
    | zero => rw [advance]; simp only [bind_time,ref_time]; omega
    | succ f =>
      rw [advance]
      simp only [bind_time,minus,lt,plus,test_time,ref_time,bind_val,decide_eq_true_eq]
      split
      · omega
      have l := ih f (size+size) (by rw [pow_succ] at u; nlinarith)
      have t := propose_le h size (advance p f (size+size)).val
      rw [Nat.succ_mul]
      omega

theorem greatest_le {n : ℕ} (h : ∀ i, (p i).time ≤ n) {r : ℕ} (u : k < 2^r) :
    (greatest p).time ≤ 16+r*(n+40) :=
  advance_le h r k 1 (by simpa)

end FastLDMI.Pulse
