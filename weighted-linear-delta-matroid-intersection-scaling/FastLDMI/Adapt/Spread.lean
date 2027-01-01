import FastLDMI.Adapt.Boost

/-!
# Applying one short factor by a verified rectangular product

All sampled coordinates and both transposes are materialized.
The dimensions m and k are bounded by the current interval size.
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

def spreadRun (d : Bank) (w : Fin k → Stage K n) (V : Rect K k n) (X : Rect K m n) :
    Result (Rect K m n) :=
  let a := tabulate (Bound.given k) fun i =>
    tabulate (Bound.given m) fun j => ⟨X j (w i).hub,5+2+1⟩
  let b := tabulate (Bound.given n) fun i =>
    tabulate (Bound.given k) fun j => ⟨V j i,5⟩
  let r := TimeSplit.run d (of b.value) (of a.value)
  let t := tabulate (Bound.given m) fun i =>
    tabulate (Bound.given n) fun j => ⟨X i j+r.value j i,5+5+1⟩
  ⟨of t.value,1+a.cost+1+b.cost+1+2+r.cost+1+t.cost⟩

def spreadCost (d : Bank) (K : Type) [Field K] (k m n : ℕ) :=
  1+rowCost k m 8+1+rowCost n k 5+1+2+TimeSplit.time d K n k m+1+rowCost m n 11

theorem spread_eq (e : d.Good) (w : Fin k → Stage K n) (V : Rect K k n) (X : Rect K m n) :
    spreadRun d w V X = ⟨spread w V X,spreadCost d K k m n⟩ := by
  have t : of (fun i j => X j (w i).hub) = (samples w X)ᵀ := rfl
  have b : of (fun i j => V j i) = Vᵀ := rfl
  simp only [spreadRun,tabulate_uniform,t,b,TimeSplit.run_eq e,← transpose_mul,
    transpose_apply]
  rfl

theorem spread_cost (h : Bank.Performance d ε C) (e : 0 ≤ ε) (K : Type) [Field K]
    (hn : 0 < n) (y : k ≤ N) (x : m ≤ N) (z : n ≤ N) (g : N ≤ u^4) :
    spreadCost d K k m n ≤ (100+TimeSplit.fee C ε N)*N*((k+m+1)*u) := by
  have p := hn.trans_le z
  have c := TimeSplit.wide h e K p z y x g
  rw [Nat.add_comm m k] at c
  have a : 0 < u := by
    by_contra! b
    simp [show u = 0 by omega] at g
    omega
  unfold spreadCost rowCost loopCost
  have r : N*(k+m+1) ≤ N*((k+m+1)*u) :=
    Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ a)
  nlinarith [Nat.mul_le_mul_right k z,Nat.mul_le_mul_right m z,
    Nat.mul_le_mul_right k x]

end
end FastLDMI.Adapt
