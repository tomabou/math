import FastLDMI.ReductionAudit.Sum
import FastLDMI.ReductionPrices

/-! # Paired costs and sums of absolute input weights -/

namespace FastLDMI.ReductionAudit
open LDMI
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 450000

variable {K A B C D I : Type} {o : Ops K ℚ} {L : ℕ}
variable [Field K] [DecidableEq K] {m : Scale K ℚ}
variable {a b c i j k : ℕ} {x : A} {f : A → B} {g : B → C}
open LDMI.Prog
open Reduction.Padding Reduction.Padding.Edit
variable {V : Type} [DecidableEq V] [Fintype V] {t l W : ℕ}
variable {P : Problem V K ℚ} {w : Shape m V t l}
set_option maxRecDepth 4800

omit [Fintype V] in
theorem sumFits {s : Finset V} {f : V → ℚ} (h : ∀ j, Fits W (f j)) :
    Fits (s.card * W) (∑ j ∈ s, f j) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Fits.zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.card_insert_of_notMem hi,Nat.succ_mul,
      Nat.add_comm (s.card*W)]
    exact (h i).add ih

omit [Field K] [DecidableEq K] in
theorem totalFits (r : V → ℕ) (d : ∀ j, Fits W (P.c j)) :
    Fits (Fintype.card V * (W+W)) (total r P) :=
  (sumFits (s := reps r P.f) (f := pairPrice P)
    (fun j => (d j).add (d _))).grow (Nat.mul_le_mul_right _ (Finset.card_le_univ _))

omit [DecidableEq V] [Fintype V] in
theorem pairs {v : Range m V} (d : ∀ j, Fits W (P.c j)) (h : W + W ≤ L) :
    OK L (pairPrices v) P := by
  unfold pairPrices
  apply OK.fit
  apply OK.tab
  intro j
  exact OK.plus_of (OK.silent rfl) (OK.silent rfl) (d _) (d _) h

omit [DecidableEq V] [Fintype V] in
theorem measure (e : Fintype.card (Axes (Fin t) (Fin l)) + 1 ≤ L) :
    OK L w.measure (1,P) := by
  unfold Shape.measure
  apply OK.fit
  apply OK.plus_of (U := 1) (V := Fintype.card (Axes (Fin t) (Fin l)) * 1)
  · exact OK.silent rfl
  · apply OK.sumAll (W := 1)
    · intro; exact OK.silent rfl
    · intro; exact Fits.one le_rfl
    · omega
  · exact Fits.one le_rfl
  · simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
    exact Fits.of_nat le_rfl
  · omega

end FastLDMI.ReductionAudit
