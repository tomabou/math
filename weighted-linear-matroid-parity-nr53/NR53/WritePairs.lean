import NR53.Striped

/-! Publish two scalar records per index in a fresh interval and preserve the previously occupied prefix. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Packing
open Finset
variable {F X Y : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}

def writePairs (a : Mem Y) (b : ℕ) (f g : ℕ → Y) : ℕ → Mem Y :=
  scan a fun i t => store (store t (b+2*i) (f i)) (b+2*i+1) (g i)

theorem write_keep (a : Mem Y) (b : ℕ) (f g : ℕ → Y) (n : ℕ) {i : ℕ} (l : i < b) :
    writePairs a b f g n i = a i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change store (store (writePairs a b f g n) (b+2*n) (f n)) (b+2*n+1) (g n) i = a i
    rw [store_other _ _ (by omega : i ≠ b+2*n+1),store_other _ _ (by omega : i ≠ b+2*n)]
    exact ih

theorem write_both (a : Mem Y) (b : ℕ) (f g : ℕ → Y) {n i : ℕ} (l : i < n) :
    writePairs a b f g n (b+2*i) = f i ∧ writePairs a b f g n (b+2*i+1) = g i := by
  induction n with
  | zero => omega
  | succ n ih =>
    have e : writePairs a b f g (n+1) =
        store (store (writePairs a b f g n) (b+2*n) (f n)) (b+2*n+1) (g n) := rfl
    rw [e]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl|v
    · simp [store]
    rw [store_other _ _ (by omega : b+2*i ≠ b+2*n+1),
      store_other _ _ (by omega : b+2*i ≠ b+2*n),
      store_other _ _ (by omega : b+2*i+1 ≠ b+2*n+1),
      store_other _ _ (by omega : b+2*i+1 ≠ b+2*n)]
    exact ih v

end NR53.Packing
