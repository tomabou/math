import NR15.Descent.Segment

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Descent

open NR53 NR53.Front NR53.Phys NR53.Repair NR15.Slope NR15.Meter NR15.Run
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n H N k d t R i₀ j₀ l b : ℕ}
  {i j r : Fin n} {x : Source F n} {S E U V : Set (Fin n)}
  {a a₀ a₁ a₂ : Bank.Old F n} {y y₀ y₁ : Panel F} {m f : Mem Bool}
  {p : Mouth.Scale} {book book' : Mem Bank.Page}
  {ι : Type*} {T : ι → ℝ}
open NR15.Pursuit
variable {A : Mem Chain.Strip}

inductive Route (x : Source F n) (A : Mem Chain.Strip) :
    ℕ → Bank.Old F n → Bank.Old F n → ℕ → ℕ → Prop
  | nil {a : Bank.Old F n} {d : ℕ} (h : x.State a) (e : finished x a) :
      Route x A d a a 0 0
  | cons {d t k b : ℕ} {a a₁ a₀ : Bank.Old F n} {i : Fin n}
      (v : Segment x a a₁ i b (A d)) (u : Route x A (d+1) a₁ a₀ k t) :
      Route x A d a a₀ (k+1) (b+t)

namespace Route
variable (v : Route x A d a a₀ k t)
include v

theorem ends : x.State a₀ ∧ finished x a₀ := by
  induction v with
  | nil h e => exact ⟨h,e⟩
  | cons _ _ ih => exact ih

theorem starts : x.State a := by
  cases v with
  | nil h _ => exact h
  | cons w _ =>
    obtain ⟨_,_,_,q,_⟩ := w.data
    exact q.live

theorem spent : k ≤ t ∧ Train.rest x a₀ + t ≤ Train.rest x a := by
  induction v with
  | nil => simp
  | cons w _ ih =>
    obtain ⟨_,_,_,q,_⟩ := w.data
    have := q.positive
    have := q.charge
    omega

theorem limit : t ≤ x.hit.toFinset.card * x.cap := by
  apply le_trans ((Nat.le_add_left _ _).trans v.spent.2)
  unfold Train.rest
  exact Finset.sum_le_card_nsmul _ _ _ fun i _ =>
    (Nat.le_add_left _ _).trans (v.starts.room i)

theorem steps : k ≤ n*x.cap := by
  have l : x.hit.toFinset.card ≤ n :=
    (Finset.card_le_univ _).trans (Fintype.card_fin n).le
  exact v.spent.1.trans (v.limit.trans (Nat.mul_le_mul_right _ l))
end Route


end NR15.Descent
