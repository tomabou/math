import FastLDMI.Window.Batched.Order

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open MM MM.Schur TimeSplit
noncomputable section
namespace Batched
variable {K : Type} [Field K] {n p m b : ℕ} {d : MM.Bank}
  {s k r H : ℕ} {Z : Zones k p} {ε C : ℝ} {u N : ℕ}
open Arms.Dag
variable {V : Type} [DecidableEq V] {j i : V}
variable {a b₀ : Line V K} {l r₀ : List (Line V K)} {v : Axis V}

def domain (e : V ≃ Fin n) (w : Fin k → Line V K) : Zones k n :=
  fun j i => decide (e.symm i ∈ (w j).zone)

def left (e : V ≃ Fin n) (w : Fin k → Line V K) : Rect K n k :=
  Matrix.of fun i j => (w j).src (e.symm i)

def right (e : V ≃ Fin n) (w : Fin k → Line V K) : Rect K k n :=
  Matrix.of fun i j => (w i).row (e.symm j)

theorem Regular.convex (h : Regular l H) (v : Axis V) :
    Zones.Convex (domain (permutation v l).value l.get) := by
  intro i a b c x y p q
  simp only [permutation,OrderTape.arrays_val,domain,decide_eq_true_eq] at p q ⊢
  exact (intervals v h.ordered _ (List.get_mem l i)).atIndex x y p q

theorem Regular.bound (h : Regular l H) (e : V ≃ Fin n) :
    Zones.Bounded (domain e l.get) H := by
  intro j
  have z := h.bounded (e.symm j)
  rw [count_eq] at z
  simpa [domain,MM.Schur.mask] using z

theorem Regular.support (h : Regular l H) (e : V ≃ Fin n) :
    Zones.Support (domain e l.get) (right e l.get) := by
  intro i j w
  exact decide_eq_true (h.supported _ (List.get_mem l i) _ w)

omit [DecidableEq V] in
theorem product (l : List (Line V K)) (e : V ≃ Fin n) (i j : V) :
    (left e l.get * right e l.get) (e i) (e j) = contribution l i j := by
  simp only [Matrix.mul_apply,contribution_eq,left,right,of_apply,Equiv.symm_apply_apply]

def unpack (d : MM.Bank) (h : 0 < s) (b : ℕ) (e : V ≃ Fin n) (w : Fin k → Line V K) :
    Result (Mat K n n) :=
  let x := tabulate (Bound.given n) fun i => tabulate (Bound.given k) fun j =>
    ⟨(w j).src (e.symm i),steps [.read,.read,.read,.read,.read,.read,.read]⟩
  let y := tabulate (Bound.given k) fun i => tabulate (Bound.given n) fun j =>
    ⟨(w i).row (e.symm j),steps [.read,.read,.read,.read,.read,.read,.read]⟩
  let z := tabulate (Bound.given k) fun i => tabulate (Bound.given n) fun j =>
    ⟨decide (e.symm j ∈ (w i).zone),steps [.read,.read,.read,.read,.read,.read,.read]⟩
  let u := restrictedRun b d h z.value (Matrix.of x.value) (Matrix.of y.value)
  ⟨u.value,x.cost+y.cost+z.cost+u.cost+steps [.read,.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.write]⟩

def prepTime (n k : ℕ) :=
  loopCost n (loopCost k 7) + loopCost k (loopCost n 7) + loopCost k (loopCost n 7)

theorem unpack_eq (g : d.Good) (h : 0 < s) (p : 0 < b) (e : V ≃ Fin n) (w : Fin k → Line V K)
    (a : Zones.Support (domain e w) (right e w)) :
    unpack d h b e w = ⟨left e w * right e w,
      prepTime n k + restrictedRunCost d K b s n (domain e w) + 12⟩ := by
  simp only [unpack,tabulate_uniform]
  exact congrArg (fun u : Result (Mat K n n) => Result.mk u.value (prepTime n k+u.cost+12))
    (restrictedRun_eq g h p (left e w) (right e w) a)

end Batched

end
end FastLDMI.Gliding
