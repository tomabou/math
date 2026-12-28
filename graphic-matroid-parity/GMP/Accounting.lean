import GMP.ExecutionTrace
import GMP.Time.Input

/-!
# Operation counts indexed by the concrete execution log

Only the per-call implementation bounds and the setup budget are input to
this part of the argument. All progress, table counts, cap identities, and
the changes in dimensions used by the summation theorem come from the
execution and preprocessing theorems.

An operation count supplied here has to be justified by an implementation.
The existence of numbers satisfying the inequalities would by itself say
nothing about the running time of a program.
-/

namespace GMP.Driver

open UMP Restart
open GMP.Time

variable {F : Type} [Field F] {n m c ℓ : ℕ} {C : ℝ}
variable {A : PairMatrix F n m} {s : Selection m} {z : Report m}

/-- The costs of individual calls. The index at a length ranges over its
actual entries, including an underfilled or empty final table. In each
short regime this covers construction and a possible fresh probe. -/
structure LocalWork (t : Trace n) (m c : ℕ) (C : ℝ) where
  steps : (ℓ : ℕ) → Fin (t.tables ℓ).length → ℕ
  finalCheck : ℕ
  h1 : ∀ ℓ : ℕ, 0 < ℓ → (ℓ : ℝ) ≤ scale n (1/8) →
    ∀ i, (steps ℓ i : ℝ) ≤ C * hUnit n m c ℓ
  j2 : ∀ ℓ : ℕ, 0 < ℓ → scale n (1/8) < (ℓ : ℝ) → (ℓ : ℝ) ≤ scale n (3/13) →
    ∀ i, (steps ℓ i : ℝ) ≤ C * jUnit n m c ℓ (1/2) 2
  j3 : ∀ ℓ : ℕ, 0 < ℓ → scale n (3/13) < (ℓ : ℝ) → (ℓ : ℝ) ≤ scale n Time.cutoff →
    ∀ i, (steps ℓ i : ℝ) ≤ C * jUnit n m c ℓ (2/5) (5/2)
  near : ∀ ℓ : ℕ, 0 < ℓ → scale n Time.cutoff < (ℓ : ℝ) → (ℓ : ℝ) ≤ Real.sqrt n →
    ∀ i, (steps ℓ i : ℝ) ≤ C * qUnit n m c ℓ
  single : ∀ ℓ : ℕ, 0 < ℓ → Real.sqrt n < (ℓ : ℝ) →
    ∀ i, (steps ℓ i : ℝ) ≤ C * search n m ℓ
  terminal : (finalCheck : ℝ) ≤ C * search n m n

namespace LocalWork

variable {t : Trace n} (w : LocalWork t m c C)

def sumAt (ℓ : ℕ) := ∑ i, w.steps ℓ i

theorem sumAt_bound {x : ℝ} (h : ∀ i, (w.steps ℓ i : ℝ) ≤ C * x) :
    (w.sumAt ℓ : ℝ) ≤ C * (t.tables ℓ).length * x := by
  rw [sumAt, Nat.cast_sum]
  calc
    _ ≤ ∑ _i : Fin (t.tables ℓ).length, C * x := Finset.sum_le_sum (fun i _ => h i)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

end LocalWork

theorem Replay.policy_schedule (h : Replay A (Policy.K n) (Policy.cap n) s z)
    (hx : (ℓ : ℝ) ≤ Real.sqrt n) :
    Schedule (Policy.factor n ℓ) (Policy.limit n ℓ) (h.trace.tables ℓ) :=
  Replay.schedule (K := Policy.factor n) (cap := Policy.limit n) h hx

/-- Build the summation interface from the same replay that proves optimality. -/
def Replay.contracts (h : Replay A (Policy.K n) (Policy.cap n) s z) (hn : 0 < n)
    (w : LocalWork h.trace m c C) : Time.Contracts h.trace m c C where
  steps := w.sumAt
  finalCheck := w.finalCheck
  h1 := by
    intro ℓ hp ha
    have hx : (ℓ : ℝ) ≤ Real.sqrt n := by
      rw [← scale_sqrt]
      exact ha.trans (scale_mono hn (by norm_num))
    have hs := h.policy_schedule hx
    obtain ⟨hk, hb⟩ := Policy.h1 hn ha
    rw [hk, hb] at hs
    exact ⟨hs, w.sumAt_bound (w.h1 _ hp ha)⟩
  j2 := by
    intro ℓ hp ha hb
    have hx : (ℓ : ℝ) ≤ Real.sqrt n := by
      rw [← scale_sqrt]
      exact hb.trans (scale_mono hn (by norm_num))
    have hs := h.policy_schedule hx
    obtain ⟨hk, hc⟩ := Policy.j2 hn hp ha hb
    rw [hk, hc] at hs
    exact ⟨hs, w.sumAt_bound (w.j2 _ hp ha hb)⟩
  j3 := by
    intro ℓ hp ha hb
    have hx : (ℓ : ℝ) ≤ Real.sqrt n := by
      rw [← scale_sqrt]
      exact hb.trans (scale_mono hn (by norm_num [Time.cutoff]))
    have hs := h.policy_schedule hx
    obtain ⟨hk, hc⟩ := Policy.j3 hn hp ha hb
    rw [hk, hc] at hs
    exact ⟨hs, w.sumAt_bound (w.j3 _ hp ha hb)⟩
  near := by
    intro ℓ hp ha hb
    have hs := h.policy_schedule hb
    obtain ⟨hk, hc⟩ := Policy.near hn hp ha hb
    rw [hk, hc] at hs
    exact ⟨hs, w.sumAt_bound (w.near _ hp ha hb)⟩
  single := by
    intro ℓ hp ha
    have hs := w.sumAt_bound (w.single _ hp ha)
    rw [h.long_single ha] at hs
    exact hs
  terminal := w.terminal

end GMP.Driver
