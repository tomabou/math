import FastLDMI.Adapt.DenseCost
import FastLDMI.Adapt.Sparse
import FastLDMI.Adapt.Motion

/-!
# Adaptive fan normalization, prices §3.4 and frontier §3.2

For each nonzero physical row, apply the preceding changes, select a
minimum-price nonzero entry, normalize, and update the scoped prices.
The sparse traversal and dense rectangular algorithm satisfy the same
serial specification, including the price vector at every stage.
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

inductive Mode
  | short
  | dense

variable [DecidableEq K]

def runWith (cutoff : Bool) (d : Bank) (hn : 0 < n) (X : Rect K k n) (Z : Zones k n)
    (ℓ : Fin k → ℤ) (q : Fin n → ℤ) : Mode → Result (Output K k n)
  | .short =>
    let v := sparse cutoff hn X Z ℓ q
    ⟨v.value,1+1+5+v.cost⟩
  | .dense =>
    let v := dense cutoff d hn X Z ℓ q
    ⟨v.value.out,1+1+5+v.cost+1⟩

abbrev run (d : Bank) (hn : 0 < n) (X : Rect K k n) (Z : Zones k n)
    (ℓ : Fin k → ℤ) (q : Fin n → ℤ) := runWith false d hn X Z ℓ q

def cost (C ε : ℝ) (N k n H u : ℕ) : Mode → ℕ
  | .short => 7+512*N*(k+1)+12*n*H^2
  | .dense => 8+(Scaling.bits N+1)*rate C ε N u*max 1 k

theorem runWith_spec (cutoff : Bool) (h : Bank.Performance d ε C) (e : 0 ≤ ε) (hn : 0 < n)
    (x : Nonzero X) (c : Ordered Z) (t : Z.Support X) (w : Z.Bounded H)
    (y : k ≤ N) (z : n ≤ N) (g : N ≤ u^4)
    (ℓ : Fin k → ℤ) (q : Fin n → ℤ) (mode : Mode) :
    GoodAt cutoff X Z ℓ q (runWith cutoff d hn X Z ℓ q mode).value ∧
    (runWith cutoff d hn X Z ℓ q mode).cost ≤ cost C ε N k n H u mode := by
  cases mode with
  | short =>
    obtain ⟨a,b⟩ := sparse_spec cutoff hn x c t y z w ℓ q
    simp only [runWith,cost]
    exact ⟨a,by omega⟩
  | dense =>
    obtain ⟨a,b⟩ := dense_spec cutoff h e hn x y z g Z ℓ q
    simp only [runWith,cost]
    exact ⟨a,by omega⟩

theorem run_spec (h : Bank.Performance d ε C) (e : 0 ≤ ε) (hn : 0 < n)
    (x : Nonzero X) (c : Ordered Z) (t : Z.Support X) (w : Z.Bounded H)
    (y : k ≤ N) (z : n ≤ N) (g : N ≤ u^4)
    (ℓ : Fin k → ℤ) (q : Fin n → ℤ) (mode : Mode) :
    Good X Z ℓ q (run d hn X Z ℓ q mode).value ∧
    (run d hn X Z ℓ q mode).cost ≤ cost C ε N k n H u mode :=
  runWith_spec false h e hn x c t w y z g ℓ q mode

theorem short_le (C ε : ℝ) (z : 0 < N) (y : k ≤ N) (x : n ≤ N) (v : H^2 ≤ N)
    (u : ℕ) : cost C ε N k n H u .short ≤ 1100*N^2 := by
  rw [cost]
  nlinarith [Nat.mul_le_mul_right N y,Nat.mul_le_mul x v]

theorem dense_le (C ε : ℝ) (z : 0 < N) (y : k ≤ N) (n H u : ℕ) :
    cost C ε N k n H u .dense ≤ 8+(Scaling.bits N+1)*rate C ε N u*N := by
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (max_le z y)) _

end
end FastLDMI.Adapt
