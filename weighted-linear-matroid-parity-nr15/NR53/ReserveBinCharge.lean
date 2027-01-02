import NR53.ReserveInbox

/-! The weighted cost of the buckets counts each input position at most once, for any nonnegative charge function. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve
open Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k i j s t l : ℕ}

open Front
variable {d : Ids} {f : ℕ → ℕ}
open Matrix Skew Skew.Hubs Skew.Hubs.Delayed Classical
variable {U H : Type} [Fintype H] [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {E : R.Resolution} {M : Table F H (Fin n)}
  {L : Posted F (Fin n)} {σ : Fin n → ℕ}
  {p : Pane F} {q : Index} {u : Stick F} {z y : Fin n → F} {a b : Fin n}
variable {g₀ g₁ : H} {o : Log F} {d₀ : I → ℝ}
variable {r₀ r₁ : Dir} {x₀ : Data F} {h₀ : Header} {f₀ : ℕ → Prop}
variable {v w v₀ v₁ : Desk F H (Fin n)} {A B : Set (Fin n)} {P : Fin n → Prop}
variable {z₀ z₁ : Office F}
variable {d₁ d₂ d₃ : Ids} {N O : Table F H (Fin n)} {D₀ : Fin n → Prop}
variable {X₀ : Data F} {G : Posted F (Fin n)} {A₀ A₁ : Set (Fin n)}
  {Y₀ Y₁ : Mem Bool}
variable {B₀ : Bins} {a₀ a₁ a₂ : Agenda}
variable {c₀ : Reserve.Config F} {s₁ s₂ : Station F} {r₀ : ℕ}
variable {w₀ w₁ w₂ : Queue F} {p₀ : Policy F}
variable {r : Mem ℕ} {x₁ x₂ x₃ : Pin} {u₀ u₁ u₂ : Inbox} {e₀ : Reserve.Event}
  {f₁ : ℕ → Reserve.Event} {E₁ E₂ : Reserve.Event → Prop}

theorem push_expense (d : Ids) (u : ℕ → ℕ) (j : ℕ) :
    NR53.Tape.expense (pushId j d) u = NR53.Tape.expense d u + u j := by
  simp only [NR53.Tape.expense,pushId,sum_range_succ,store_same]
  exact congrArg (· + u j) (sum_congr rfl fun i h =>
    congrArg u (store_other _ _ (mem_range.mp h).ne))

theorem bins_expense (f : Mem ℕ) (m : ℕ) (W : Finset ℕ) (u : ℕ → ℕ) :
    ∑ j ∈ W, NR53.Tape.expense (bins f m j) u ≤ ∑ i ∈ range m, u i := by
  induction m with
  | zero => simp [bins,scan,nil,NR53.Tape.expense]
  | succ m ih =>
    have v : (∑ j ∈ W, NR53.Tape.expense (bins f (m+1) j) u) ≤
        ∑ j ∈ W, (NR53.Tape.expense (bins f m j) u + if j = f m then u m else 0) := by
      apply sum_le_sum
      intro j _
      change NR53.Tape.expense (store (bins f m) (f m) (pushId m (bins f m (f m))) j) u ≤ _
      by_cases e : j = f m
      · subst j;rw [store_same,ite_eq_left rfl,push_expense]
      rw [store_other _ _ e,ite_eq_right e,Nat.add_zero]
    rw [sum_add_distrib] at v
    rw [sum_range_succ]
    exact v.trans (Nat.add_le_add ih (by simp;split <;> omega))

end NR53.Reserve
