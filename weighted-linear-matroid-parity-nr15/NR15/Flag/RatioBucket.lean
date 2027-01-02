import NR15.Flag.OrderedCenters

/-! Use the distance to the closer end as a sparse address. No
prefix summation over a variable number of groups is needed in
order to name the correction sources of one scale. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ratio
open NR53 NR15.Run Finset
variable {F : Type} [Field F] [DecidableEq F]
    {m n i j L k l : ℕ} {α β b : ℤ}

def edge (n j : ℕ) := min (j-1) (n-(j+2))
def height (n j : ℕ) := max 1 (edge n j)
def ready (n j L : ℕ) := L ≤ height n j ∧ height n j < 2*L
def keyed (n j : ℕ) := if j ≤ n-j-1 then 2*j else 2*(n-j-1)+1
def priced (n j : ℕ) (α β b : ℤ) := edge n j = 0 ∧ (b = α ∨ b = β)

instance (n j L : ℕ) : Decidable (ready n j L) := by unfold ready; infer_instance
instance (n j : ℕ) (α β b : ℤ) : Decidable (priced n j α β b) := by unfold priced; infer_instance

theorem unique (a : i < n) (b : j < n) (e : keyed n i = keyed n j) : i = j := by
  unfold keyed at e
  split_ifs at e <;> omega

theorem compact (g : ready n j L) : keyed n j < 6*L := by
  unfold ready height edge at g
  unfold keyed
  split <;> omega

theorem small (e : priced n j α β b) : keyed n j < 4 := by
  unfold priced edge at e
  unfold keyed
  split <;> omega

theorem plain (g : ready n j L) (e : priced n j α β b) : L = 1 := by
  unfold ready height at g
  unfold priced at e
  omega

theorem level_exists (n j : ℕ) :
    ∃ l ≤ Nat.log 2 (n+1), ready n j (2^l) := by
  have p : 0 < height n j := by simp [height]
  have t : height n j ≤ n+1 := by unfold height edge; omega
  refine ⟨Nat.log 2 (height n j),Nat.log_mono_right t,Nat.pow_log_le_self 2 p.ne',?_⟩
  simpa [pow_succ,mul_comm] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) (height n j)

theorem level_unique (a : ready n j (2^k)) (b : ready n j (2^l)) : k = l := by
  have le {k l : ℕ} (u : ready n j (2^k)) (v : ready n j (2^l)) : k ≤ l := by
    by_contra! q
    have m := Nat.pow_le_pow_right (show 0 < 2 by decide) (Nat.succ_le_of_lt q)
    rw [pow_succ,mul_comm] at m
    exact v.2.not_ge (m.trans u.1)
  exact le_antisymm (le a b) (le b a)

end NR15.Flag.Ratio
