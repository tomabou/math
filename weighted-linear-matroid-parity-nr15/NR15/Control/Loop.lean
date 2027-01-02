import NR53.DelayLoop

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Control


open NR53 Finset
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {S X Y Z : Type} 
  {g h i j m n k d : ℕ} {μ δ σ : ℝ}

/-- The proof-state S can store an arbitrary trace. Only the encoding into
X is available to the loop body, also on its last padded iterations. -/
structure Loop (F S X : Type) [Field F] [DecidableEq F] where
  encode : S → X
  level : S → ℕ
  ok : S → Prop
  next : S → S
  fee : S → ℝ
  one : ∀ s, ok s → 1 ≤ fee s
  stay : ∀ s, ok s → ok (next s)
  bounded : ∀ s, ok s → level (next s) ≤ level s
  paid : Paced F (fun s : {s // ok s} => encode s) (fun s => encode (next s))
    (fun s => fee s) (fun s => level s)

namespace Loop
variable (a : Loop F S X) (s : S)
def reach (i : ℕ) := (a.next)^[i] s
def charge (n : ℕ) := ∑ i ∈ range n, a.fee (a.reach s i)
@[simp] theorem reach_zero : a.reach s 0 = s := rfl
theorem reach_add (m n : ℕ) : a.reach s (m+n) = a.reach (a.reach s n) m :=
  Function.iterate_add_apply ..
theorem reach_next (n : ℕ) : a.reach s (n+1) = a.next (a.reach s n) :=
  Function.iterate_succ_apply' ..
theorem after (n : ℕ) : a.reach s (n+1) = a.reach (a.next s) n :=
  Function.iterate_succ_apply ..
@[simp] theorem charge_zero : a.charge s 0 = 0 := sum_range_zero ..
theorem charge_next (n : ℕ) :
    a.charge s (n+1) = a.charge s n + a.fee (a.reach s n) := sum_range_succ ..
theorem charge_after (n : ℕ) :
    a.charge s (n+1) = a.fee s + a.charge (a.next s) n := by
  unfold charge
  rw [sum_range_succ',add_comm]
  simp only [after,reach_zero]

variable {s} (u : a.ok s)
include u
theorem legal (n : ℕ) : a.ok (a.reach s n) := by
  induction n with
  | zero => exact u
  | succ n ih => rw [reach_next];exact a.stay _ ih

theorem limit (n : ℕ) : a.level (a.reach s n) ≤ a.level s := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [reach_next];exact (a.bounded _ (a.legal u n)).trans ih

theorem enough (n : ℕ) : (n:ℝ) ≤ a.charge s n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [charge_next,Nat.cast_add_one]
    exact add_le_add ih (a.one _ (a.legal u n))

end Loop


end NR15.Control
