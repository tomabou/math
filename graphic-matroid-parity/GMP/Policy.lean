import GMP.Preprocess
import GMP.Serial

/-!
# Integer length tests and the deterministic driver

The program uses integer powers exclusively. The exponents 128 and 160
come from raising the two intermediate quota inequalities to common
denominator 64. Numbering the layers by k makes their actual length 2k+1.

`reference` instantiates the whole policy, including preprocessing, but
uses the explicit power-set shortest-gain routine as its search backend.
-/

namespace GMP.Policy

open Driver

/-- Locate the final true point of a monotone predicate bracketed by
`lo ≤ target < hi`. Each recursive level uses one test. -/
def bisect (test : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | f+1, lo, hi =>
    let mid := (lo+hi)/2
    if test mid then bisect test f mid hi else bisect test f lo mid

theorem bisect_eq {test : ℕ → Bool} {target : ℕ}
    (ht : ∀ x, test x = true ↔ x ≤ target) {f lo hi : ℕ}
    (hl : lo ≤ target) (hh : target < hi) (hw : hi ≤ lo + 2^f) :
    bisect test f lo hi = target := by
  induction f generalizing lo hi with
  | zero =>
    rw [pow_zero] at hw
    rw [bisect]
    omega
  | succ f ih =>
    rw [pow_succ] at hw
    simp only [bisect]
    split
    · next h => exact ih ((ht _).mp h) hh (by omega)
    · next h => exact ih hl (lt_of_not_ge (mt (ht _).mpr h)) (by omega)

/-- Uniform binary search from 0 through n. -/
def rounded (n ℓ u : ℕ) : ℕ :=
  bisect (fun b => decide (b^u * ℓ^64 ≤ n^63)) (Nat.clog 2 (n+1)) 0 (n+1)

theorem rounded_eq {n ℓ u target : ℕ} (h : target ≤ n)
    (hp : ∀ b : ℕ, b^u * ℓ^64 ≤ n^63 ↔ b ≤ target) :
    rounded n ℓ u = target := by
  apply bisect_eq (fun b => by simpa only [decide_eq_true_eq] using hp b)
    (Nat.zero_le _) (Nat.lt_succ_of_le h)
  simpa only [zero_add] using Nat.le_pow_clog (by decide : 1 < 2) (n+1)

/-- Factor in the underfilled-table inequality (S5) or (T0). -/
def factor (n ℓ : ℕ) : ℕ := if ℓ^13 ≤ n^3 then ℓ else 1

/-- The H1 cap n+1 can never be reached. The safety floor of one is
irrelevant inside the loop and keeps the function total outside it. -/
def limit (n ℓ : ℕ) : ℕ :=
  if ℓ^8 ≤ n then n+1
  else if ℓ^13 ≤ n^3 then max 1 (rounded n ℓ 128)
  else if ℓ^2000 ≤ n^999 then max 1 (rounded n ℓ 160)
  else max 1 (n / ℓ^2)

/-- Integer criterion for choosing the packed implementation of the last layer range. -/
def packed (n ℓ : ℕ) : Bool := decide ((n / ℓ^2 + 2)^10000 ≤ Nat.clog 2 (2*n))

def K (n : ℕ) : ℕ → ℕ := factor n ∘ Driver.dist

def cap (n : ℕ) : ℕ → ℕ := limit n ∘ Driver.dist

theorem limit_pos (n ℓ : ℕ) : 0 < limit n ℓ := by
  unfold limit
  split
  · omega
  · split
    · omega
    · split <;> omega

theorem cap_pos (n k : ℕ) : 0 < cap n k := limit_pos n _

theorem factor_pos (n k : ℕ) : 0 < K n k := by
  simp only [K, Function.comp_apply, factor, Driver.dist]
  by_cases he : (2*k+1)^13 ≤ n^3
  · simp only [he, ite_true]; omega
  · simp only [he, ite_false]; exact Nat.zero_lt_one

variable {n m : ℕ}

/-- A provider for a single shortest-gain call. -/
abbrev Provider := ∀ a b : ℕ, Instance (Fin a) (Fin b) → Serial.Next b

/-- Preprocess, solve the reduced instance with the given search, and lift. -/
def solveWith (next : Provider) (G : Instance (Fin n) (Fin m)) : UMP.Selection m :=
  G.preprocess (fun a b H => (Serial.execute H (next a b H) (cap a)).answer)

theorem solveWith_maximum (next : Provider)
    (h : ∀ a b, 0 < a → 0 < b → a ≤ 4*b → b ≤ a^4 →
      ∀ H : Instance (Fin a) (Fin b), Serial.Exact H.matrix (next a b H))
    (G : Instance (Fin n) (Fin m)) : G.Maximum (solveWith next G) := by
  apply Instance.preprocess_maximum
  intro a b ha hb ha' hb' H
  exact Serial.execute_maximum H (h a b ha hb ha' hb' H) (cap a) (cap_pos a)

/-- The supplied deterministic reference oracle for small instances. -/
def referenceNext : Provider := fun _ _ H => UMP.Reference.next H.matrix

def reference (G : Instance (Fin n) (Fin m)) := solveWith referenceNext G

/-- Unconditional correctness on all finite labelled inputs, including empty ones. -/
theorem reference_maximum (G : Instance (Fin n) (Fin m)) : G.Maximum (reference G) :=
  solveWith_maximum referenceNext
    (fun _ _ _ _ _ _ H s _ => UMP.Reference.next_spec H.matrix s) G

end GMP.Policy
