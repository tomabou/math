import FastLDMI.Adapt.Local

/-!
# Counting support traversals

A chosen hub belongs to at most H later scopes. The sum of all
support lengths is bounded by nH, by counting incidences the other
way. These two counts control the actual work of the short-height loop.
-/

namespace FastLDMI.Adapt

open Matrix Finset LDMI Polar Polar.Frontier MM MM.Schur TimeSplit Sweep
open scoped Matrix
noncomputable section

variable {K : Type} [Field K] {m n k r p H u M N : ℕ} {d : Bank} {C ε : ℝ}
  {i j b : Fin n} {t s : Fin k} {f g x y : Fin n → K}
  {q : Fin n → ℤ} {ℓ : Fin k → ℤ} {Z : Zones k n}
  {X Y V : Rect K k n}
variable {a : Stage K n} {w v : Fin k → Stage K n} {o : Output K k n}

omit [Field K]

def firstSum (f : Fin k → ℕ) (p : ℕ) := ∑ i, if i.val < p then f i else 0

theorem first_zero (f : Fin k → ℕ) : firstSum f 0 = 0 := by simp [firstSum]

theorem first_succ (f : Fin k → ℕ) (t : Fin k) :
    firstSum f (t.val+1) = firstSum f t.val + f t := by
  have e (i : Fin k) : (if i.val < t.val+1 then f i else 0) =
      (if i.val < t.val then f i else 0)+(if i = t then f t else 0) := by
    by_cases y : i = t
    · subst i; simp
    · simp only [if_neg y,add_zero,show i.val < t.val+1 ↔ i.val < t.val by omega]
  simp only [firstSum,e,sum_add_distrib]; simp

theorem first_agree {f g : Fin k → ℕ} (h : ∀ i, i.val < p → f i = g i) :
    firstSum f p = firstSum g p := by
  apply sum_congr rfl
  intro i _
  split
  · exact h i ‹_›
  · rfl

def costUntil (w : Fin k → Stage K n) (Z : Zones k n) (j : Fin k) :=
  firstSum (fun i => work w Z i j)

def spent (w : Fin k → Stage K n) (Z : Zones k n) (p : ℕ) :=
  firstSum (fun j => costUntil w Z j j.val) p

theorem spent_step (w : Fin k → Stage K n) (Z : Zones k n) (t : Fin k) (a : Stage K n) :
    spent (Function.update w t a) Z (t.val+1) =
      spent w Z t.val + costUntil w Z t t.val := by
  have e (j : Fin k) (h : j.val ≤ t.val) :
      costUntil (Function.update w t a) Z j j.val = costUntil w Z j j.val := by
    apply first_agree
    intro i r
    simp [work,show i ≠ t by omega]
  rw [spent,first_succ,e t le_rfl]
  exact congrArg (· + _) (first_agree fun j h => e j h.le)

theorem sum_sizes (s : Zones.Bounded Z H) :
    ∑ i, (mask (Z i)).card ≤ n*H := by
  have eq (z : Flags n) : (mask z).card = ∑ j, if z j then 1 else 0 := by
    simp [mask]
  simp only [eq]
  rw [sum_comm]
  calc
    _ ≤ ∑ _ : Fin n, H := by
      refine sum_le_sum fun j _ => ?_
      simpa [← sum_filter,mask] using s j
    _ = _ := by simp

theorem spent_bound (s : Zones.Bounded Z H) (w : Fin k → Stage K n) :
    spent w Z k ≤ n*H^2 := by
  have r (i : Fin k) : ∑ j, work w Z i j ≤ H*(mask (Z i)).card := by
    have p := Nat.mul_le_mul_right (mask (Z i)).card (s (w i).hub)
    simpa [mask,work,← sum_filter] using p
  calc
    _ ≤ ∑ j, ∑ i, work w Z i j := by
      simp only [spent,firstSum,costUntil,Fin.isLt,if_true]
      refine sum_le_sum fun j _ => sum_le_sum fun i _ => ?_
      split <;> omega
    _ = ∑ i, ∑ j, work w Z i j := sum_comm
    _ ≤ ∑ i, H*(mask (Z i)).card := sum_le_sum fun i _ => r i
    _ = H*∑ i, (mask (Z i)).card := (mul_sum ..).symm
    _ ≤ H*(n*H) := Nat.mul_le_mul_left _ (sum_sizes s)
    _ = _ := by ring

end
end FastLDMI.Adapt
