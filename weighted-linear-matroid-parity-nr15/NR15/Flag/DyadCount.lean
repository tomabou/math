import NR15.Flag.DyadSpan

/-! At each depth a surviving copy occurs in at most two
selected intervals. The earlier block is the right child of its
parent, and the later block is the left child of its parent. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Dyad
open NR53 NR15.Run Finset
variable {F : Type} [Field F] [DecidableEq F]
    {a b c i j k l t m n w h : ℕ} {P : ℕ → Prop}
    {ι : Type*} {T : ι → ℝ}


def Period (P : ℕ → Prop) := ∀ a b c, a ≤ b → b ≤ c → P a → P c → P b

theorem covered (d : 0 < w) (h : Period P) (u : Whole P w a) (v : Whole P w b)
    (p : a ≤ 2*k) (q : 2*(k+1) ≤ b+1) : Whole P (2*w) k := by
  intro i t
  apply h _ _ _ _ _ (u _ (begins d)) (v _ (ends d))
  · rw [Inside,mul_comm 2 w,mul_assoc,mul_assoc] at t
    exact (Nat.mul_le_mul_left w p).trans t.1
  rw [Inside,mul_comm 2 w,mul_assoc,mul_assoc] at t
  have := t.2.trans_le (Nat.mul_le_mul_left w q)
  omega

theorem flipped (d : 0 < w) (h : Period P) (u : Chosen P w a) (v : Chosen P w b)
    (r : a < b) : a % 2 = 1 ∧ b % 2 = 0 := by
  constructor
  · by_contra y
    exact u.2 (covered d h u.1 v.1 (by omega) (by omega))
  by_contra y
  exact v.2 (covered d h u.1 v.1 (by omega) (by omega))

theorem limited {s : Finset ℕ} (d : 0 < w) (h : Period P)
    (u : ∀ k ∈ s, Chosen P w k) : s.card ≤ 2 := by
  rw [← card_range 2]
  apply card_le_card_of_injOn (fun i => i % 2)
  · intro i _
    exact mem_range.mpr (Nat.mod_lt _ (by decide))
  intro i p j q e
  dsimp only at e
  rcases lt_trichotomy i j with g|g|g
  · have := flipped d h (u _ p) (u _ q) g; omega
  · exact g
  have := flipped d h (u _ q) (u _ p) g; omega

end NR15.Flag.Dyad
