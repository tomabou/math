import NR53.TieLabSpanWalk

/-! Packing adjacent directives preserves the total active length of every physical axis. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Reduce.Peel.BySpan
open Wedge Spin Spin.Fold Replace
variable {F : Type} [Field F] {I : Type*} {n k i o : ℕ}
  {t u : Replace.Packet F} {a b : Slip F (Fin n)} {xs ys : List (Slip F (Fin n))}
open scoped Classical
variable {x y : Item F}
variable [DecidableEq F] {X : Type} {ι : Type*} {T : ι → ℝ}
  {j l p : ℕ} {μ : Fin n → Fin n} {π : Fin n → ℤ} {c h : Fin n}

variable {mp : Mem (ℕ × F × F)} {q : Fin n → F × F} {p₀ : Mem ℤ}
  {z : State F}
open Finset Phys.Reader.Collect.ByOwner

theorem placed (n i k : ℕ) (t : Replace.Packet F) (x : Item F) :
    spanAt (put n t k x) i =
      partialSpan t i k + if x.1.2.2.2.2 i then x.1.2.2.2.1.toNat else 0 := by
  unfold spanAt put partialSpan
  rw [sum_range_succ]
  congr 1
  · refine sum_congr rfl (fun j h => ?_)
    simp only [store,ite_eq_right (mem_range.mp h).ne]
  · simp

theorem one (n : ℕ) (i : Fin n) (t : Replace.Packet F) (x : Item F) :
    spanAt (Reduce.update n x t) i.val ≤
      spanAt t i.val + if x.1.2.2.2.2 i.val then x.1.2.2.2.1.toNat else 0 := by
  rw [Reduce.update]
  split
  next h =>
    split
    next g =>
      have u : 0 < t.1 := of_decide_eq_true h
      have e : spanAt t i.val = partialSpan t i.val (t.1-1+1) := by
        rw [Nat.sub_add_cancel u]; rfl
      have m : x.1.2.2.2.2 i.val = (t.2.1.2 (t.1-1)).2.2.2.2 i.val := by
        unfold test at g
        split at g
        · exact (masks_ok _ _ _).mp g i
        contradiction
      rw [placed,e,partialSpan,partialSpan,sum_range_succ]
      simp only [overlay,fetch,m]
      by_cases y : (t.2.1.2 (t.1-1)).2.2.2.2 i.val = true <;>
        simp [y]
      omega
    rw [placed]
    exact le_refl _
  rw [placed]
  exact le_refl _

theorem packed (n : ℕ) (t : Replace.Packet F) (i : Fin n) :
    spanAt (pack n t) i.val ≤ spanAt t i.val := by
  suffices ∀ k, spanAt (scanTo n t k) i.val ≤ partialSpan t i.val k from this t.1
  intro k
  induction k with
  | zero => exact le_refl _
  | succ k ih =>
    rw [partialSpan,sum_range_succ]
    exact (one _ i _ _).trans (Nat.add_le_add_right ih _)

end NR53.Branched.Reduce.Peel.BySpan
