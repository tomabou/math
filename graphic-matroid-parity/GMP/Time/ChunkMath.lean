import GMP.Time.Chunks
import Mathlib.Tactic.Ring

/-!
# Extraction and highest-difference correctness

Each index represents a bounded block. Little-endian digits are
selected in order. A positive third component records the highest
differing digit of the two inputs, plus one.
-/

namespace GMP.Cost.Chunk

variable {a m i n : ℕ}

theorem bit_cases (a i : ℕ) : bit a i = 0 ∨ bit a i = 1 := by
  unfold bit
  omega

theorem bit_mod (a : ℕ) (h : i < n) : bit (a % 2^n) i = bit a i := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt h)
  rw [bit,bit,hk,show i.succ+k = i+(1+k) by omega,pow_add,Nat.mod_mul_right_div_self,
    pow_add,pow_one,Nat.mod_mul_right_mod]

theorem extract_congr {z t : ℕ} (ha : ∀ i < n, bit a i = bit z i)
    (hm : ∀ i < n, bit m i = bit t i) : extract a m n = extract z t n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [extract,extract,ih (fun i hi => ha i (by omega)) (fun i hi => hm i (by omega)),
      ha _ (Nat.lt_succ_self _),hm _ (Nat.lt_succ_self _)]

theorem extract_mod (a m n : ℕ) : extract (a%2^n) (m%2^n) n = extract a m n :=
  extract_congr (fun _ h => bit_mod _ h) (fun _ h => bit_mod _ h)

/-- Select the indicated bits in order, starting at the least
significant digit. -/
def selected (a m : ℕ) : ℕ → List ℕ
  | 0 => []
  | i+1 => selected a m i ++ if bit m i = 1 then [bit a i] else []

def value : List ℕ → ℕ
  | [] => 0
  | x :: xs => x + 2 * value xs

theorem value_snoc (xs : List ℕ) (v : ℕ) :
    value (xs ++ [v]) = value xs + 2^xs.length * v := by
  induction xs with
  | nil => simp [value]
  | cons x xs ih =>
    simp only [List.cons_append,value,ih,List.length_cons,pow_succ]
    ring

theorem selected_spec (a m n : ℕ) :
    (extract a m n).1 = value (selected a m n) ∧
      (extract a m n).2.1 = 2^(selected a m n).length := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rcases bit_cases m n with h | h
    · simp [extract,h,selected,ih.1,ih.2]
    simp [extract,h,selected,ih.1,ih.2,value_snoc,pow_succ,Nat.mul_two]

theorem extract_bounds (a m n : ℕ) :
    (extract a m n).1 < (extract a m n).2.1 ∧
    (extract a m n).2.1 ≤ 2^n ∧ (extract a m n).2.2 ≤ n := by
  induction n with
  | zero => simp [extract]
  | succ n ih =>
    rcases bit_cases a n with ha | ha <;> rcases bit_cases m n with hm | hm <;>
      simp [extract,ha,hm,pow_succ] <;> omega

/-- Zero means all bits agree. A positive result identifies an actual
disagreement and all more significant bits agree. -/
theorem highest_spec (a m n : ℕ) :
    let d := (extract a m n).2.2
    (0 < d → bit a (d-1) ≠ bit m (d-1)) ∧
      ∀ i, d ≤ i → i < n → bit a i = bit m i := by
  induction n with
  | zero => simp [extract]
  | succ n ih =>
    by_cases h : bit a n = bit m n
    · simp only [extract,h,ite_true]
      refine ⟨ih.1,?_⟩
      intro i hi hn
      by_cases e : i = n
      · exact e ▸ h
      exact ih.2 i hi (by omega)
    simp [extract,h]
    intros; omega

/-- Concatenate a lower and an upper block. Only ordinary index
arithmetic and a zero comparison are needed. -/
def combine (offset : ℕ) (lo hi : Out) : Out :=
  (lo.1 + lo.2.1 * hi.1,lo.2.1 * hi.2.1,
    if hi.2.2 = 0 then lo.2.2 else offset + hi.2.2)

theorem bit_offset (a b i : ℕ) : bit a (b+i) = bit (a/2^b) i := by
  rw [bit,bit,pow_add,Nat.div_div_eq_div_mul]

theorem extract_append (a m b n : ℕ) :
    extract a m (b+n) = combine b (extract a m b) (extract (a/2^b) (m/2^b) n) := by
  induction n with
  | zero => simp [combine,extract]
  | succ n ih =>
    rw [← Nat.add_assoc,extract,ih,extract]
    simp only [combine,bit_offset,Prod.mk.injEq]
    refine ⟨by ring,by ring,?_⟩
    by_cases e : bit (a/2^b) n = bit (m/2^b) n
    · simp [e]
    simp [e,Nat.add_assoc]

end GMP.Cost.Chunk
