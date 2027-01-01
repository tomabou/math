import FastLDMI.Numeric
import FastLDMI.Core.Entry

/-!
# Entry to a digit and preservation of the completed family

A fresh matrix can have auxiliary terminals. Its completed family must
agree with the original one. No identification of partial supports between
two different digits is required.

The first inequality on the potential follows from the one-vertex start.
At every later entry it suffices for the new potential to dominate twice
the old marked cost on the old support. Both statements give a comparator
in the precise format needed by the amortization.
-/

open Finset LDMI LDMI.Check

namespace FastLDMI.Numeric.Dispatch.Engine

open Scaling

variable {K X : Type} {t m i : ℕ} [Field K]
    {E : Engine t m (Fin i) K X} {x y : Node t m X}
    {A B : Mat (Axes (Fin t) (Fin i)) K} {F : Finset (Fin i) → Prop}
    {b c : Fin i → ℤ} {u f α : ℕ}

def firstFloor (n : ℕ) : ℤ := -((n : ℤ) * (2 * (1 + Driver.reset n)))

theorem firstAllowance (n : ℕ) :
    0 ≤ firstFloor n + (allowance n (quota n) : ℤ) := by
  unfold firstFloor Driver.reset allowance
  rw [Nat.cast_mul]
  have h : 2 * (1 + (base (quota n) : ℤ)) ≤
      ((4 * (1 + base (quota n) + 2 * quota n) : ℕ) : ℤ) := by omega
  have := Int.mul_le_mul_of_nonneg_left h (Int.natCast_nonneg n)
  omega

omit [Field K] in
theorem Reset.cost (h : E.Reset x) (b : Fin i → ℤ) (s : Finset (Fin i)) :
    (E.snap x).cost b s = total (marked b (fun _ => Driver.reset E.n)) s := by
  have eq : (E.snap x).z = fun _ => Driver.reset E.n := funext h
  rw [Snapshot.cost,eq]

theorem Reset.initial (h : E.Reset x) (ok : E.Good x A b)
    (sgn : ∀ j, b j = -1 ∨ b j = 0)
    (lo : firstFloor E.n ≤ (E.snap x).potential b) : E.Comparator A b x := by
  obtain ⟨s,hs⟩ := ok.valid.feasible
  refine ⟨s,hs,?_⟩
  rw [h.cost]
  have neg := First.cost_nonpos sgn (l:=Driver.reset E.n) (by
    exact Int.natCast_nonneg _) s
  have e := firstAllowance E.n
  omega

/-- The potential carried between digits is computed from the actual
exit state, including all final marks. -/
def previous (E : Engine t m (Fin i) K X) (b : Fin i → ℤ) (y : Node t m X) :=
  2 * (E.snap y).paid b

theorem Reset.refine (h : E.Reset x) (le : i ≤ E.n)
    (done : E.FinishedDigit B b y) (same : Complete B = Complete A)
    (step : Follows b c) (lo : E.previous b y ≤ (E.snap x).potential c) :
    E.Comparator A c x := by
  have ok : Complete A (E.face y).origin := by rw [← same]; exact done.minimum.1
  refine ⟨_,ok,?_⟩
  rw [h.cost]
  have gap := (switch_gap (s:=(E.face y).origin) le done.marks step).2
  change 2 * total (marked b (fun j => ((E.face y).marks j).z)) (E.face y).origin ≤ _ at lo
  unfold Driver.reset
  omega

/-- Local conditions on an entry. The completed family, clock bound,
and initialized marks refer to the same physical state. -/
structure Prepared (E : Engine t m (Fin i) K X) (F : Finset (Fin i) → Prop)
    (A : Mat (Axes (Fin t) (Fin i)) K) (b : Fin i → ℤ) (x : Node t m X) (u α : ℕ) :
    Prop where
  same : Complete A = F
  system : E.System A b
  good : E.Good x A b
  reset : E.Reset x
  payment : Nonempty (E.Payment A b x u (α * E.n * E.data.M))

theorem Prepared.pairs (p : E.Prepared F A b x u α) : i ≤ E.n := by
  simpa using p.system.pairs

theorem Prepared.initial (p : E.Prepared F A b x u α)
    (sgn : ∀ j, b j = -1 ∨ b j = 0)
    (lo : firstFloor E.n ≤ (E.snap x).potential b) : E.Comparator A b x :=
  p.reset.initial p.good sgn lo

theorem Prepared.refine (p : E.Prepared F A c x u α)
    (done : E.FinishedDigit B b y) (same : Complete B = F)
    (step : Follows b c) (lo : E.previous b y ≤ (E.snap x).potential c) :
    E.Comparator A c x :=
  p.reset.refine p.pairs done (same.trans p.same.symm) step lo

end FastLDMI.Numeric.Dispatch.Engine
