import FastLDMI.Drift.Power

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Drift
open Star Polar Global.Finder Even
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {s : Slots V} {h i j k p y : V} {f g z x r : V → K} {B : Matrix V V K}
    {q : V → ℤ} {a : ℤ} {d u : Finset V} {l m n : ℕ}
    {w : Heavy.Problem s B f h q a}


def shade (q : V → ℤ) (l : ℤ) (x : V → K) : V → K :=
  fun i => if q i = l then x i else 0

def rest (q : V → ℤ) (l : ℤ) (x : V → K) : V → K :=
  fun i => if q i = l then 0 else x i

theorem rest_killed (e : ∀ i, f i ≠ 0 → q i = a)
    (b : f ⬝ᵥ x = 0) (r : ℤ) : f ⬝ᵥ rest q r x = 0 := by
  by_cases y : a = r
  · refine sum_eq_zero fun i _ => ?_
    by_cases t : f i = 0
    · rw [t,zero_mul]
    rw [rest,if_pos ((e i t).trans y),mul_zero]
  refine Eq.trans (b:=f ⬝ᵥ x) (sum_congr rfl fun i _ => ?_) b
  by_cases t : f i = 0
  · rw [t,zero_mul,zero_mul]
  rw [rest,if_neg ((e i t).trans_ne y)]

theorem reflect (c : Arms.Broken B d)
    (e : ∀ i, f i ≠ 0 → q i = a) (b : ∀ i j, B i j ≠ 0 → q i + q j = 0)
    (r : ℤ) (g : KernelTest B d f (shade q r z)) : KernelTest B d f z := by
  rw [c.test]
  intro x t u v
  have n : Null B d (rest q r x) := by
    refine ⟨fun i m => by simp [rest,t.1 i m],?_⟩
    intro i k
    exact rest_killed (q:=q) (a:= -q i) (f:=B i) (fun j y => by
      have := b i j y;omega) (t.2 i k) r
  have h := Arms.tested g _ n (rest_killed e u r) (by
    refine sum_eq_zero fun i _ => ?_
    unfold shade rest;split <;> simp)
  apply Arms.tested g _ t u
  refine Eq.trans (b:=z ⬝ᵥ x) (sum_congr rfl fun i _ => ?_) v
  by_cases a : q i = r
  · rw [shade,if_pos a]
  have f := congrFun h i
  simp [a,rest] at f
  rw [f,mul_zero,mul_zero]


end
end FastLDMI.Drift
