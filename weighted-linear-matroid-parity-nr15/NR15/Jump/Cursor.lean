import NR53.Buckets

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Jump

open NR53 Finset
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ}
  {n m i j k u v w l : ℕ} {r s K : Mem Bool} {a : Mem ℕ}

def stop (r : Mem Bool) (n i : ℕ) := i = n ∨ r i = true

def head (r : Mem Bool) (i : ℕ) := i = 0 ∨ r (i-1) = true

def First (r : Mem Bool) (n i j : ℕ) :=
  i ≤ j ∧ j ≤ n ∧ stop r n j ∧ ∀ t, i ≤ t → t < j → r t = false

structure Chain (K r : Mem Bool) (n : ℕ) (a : Mem ℕ) : Prop where
  includes : ∀ i, K i = true → r i = true
  step : ∀ i ≤ n, head r i → First r n i (a i)
  gate : ∀ i ≤ n, stop K n i → a i = i

def Valid (K r : Mem Bool) (n i : ℕ) := i ≤ n ∧ (head r i ∨ stop K n i)

theorem Chain.cursor (b : Chain K r n a) (g : Valid K r n i) :
    First r n i (a i) := by
  rcases g.2 with h|h
  · exact b.step i g.1 h
  rw [b.gate i g.1 h]
  exact ⟨le_rfl,g.1,h.imp_right (b.includes i),fun _ t e => (Nat.not_lt.mpr t e).elim⟩

theorem First.eq (g : First r n i j) (f : First r n u j)
    (h : head r i) (b : head r u) : i = u := by
  have l : ∀ k, head r k → k ≤ j → ∀ p, First r n p j → k ≤ p := by
    intro k q t p w
    by_contra! e
    have y := w.2.2.2 (k-1) (by omega) (by omega)
    rcases q with rfl|q
    · omega
    simp [y] at q
  exact le_antisymm (l i h g.1 u f) (l u b f.1 i g)

theorem init (K : Mem Bool) (n : ℕ) : Chain K (fun _ => true) n (fun i => i) :=
  ⟨fun _ _ => rfl,fun i h _ => ⟨le_rfl,h,Or.inr rfl,fun _ p q => (Nat.not_lt.mpr p q).elim⟩,
    fun _ _ _ => rfl⟩


end NR15.Jump
