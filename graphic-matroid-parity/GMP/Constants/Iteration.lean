import GMP.Constants.Move

/-!
# A fixed first argument in both loop forms

The counter remains the first argument of the loop body. The pool
is carried as part of the state and moved between the first two
slots when the body is invoked.
-/

namespace GMP.Execution.Constants

variable {X : Type} {ks : List ℕ}

def attach (ks : List ℕ) (z : Log X) : Log (Pool ks × X) :=
  ((pool ks,z.1),z.2)

theorem repeat_pool (a : ℕ × X → Log X)
    (b : ℕ × (Pool ks × X) → Log (Pool ks × X))
    (body : ∀ i x, b (i,pool ks,x) = attach ks (a (i,x))) (n i : ℕ) (x : X) :
    repeatFrom b n i (pool ks,x) = attach ks (repeatFrom a n i x) := by
  induction n generalizing i x with
  | zero => rfl
  | succ n ih =>
    simp only [repeatFrom,body,attach,ih]

theorem stop_pool (a : ℕ × X → Log (X × Bool))
    (b : ℕ × (Pool ks × X) → Log ((Pool ks × X) × Bool))
    (body : ∀ i x, b (i,pool ks,x) =
      (((pool ks,(a (i,x)).1.1),(a (i,x)).1.2),(a (i,x)).2)) (n i : ℕ) (x : X) :
    stopFrom b n i (pool ks,x) = attach ks (stopFrom a n i x) := by
  induction n generalizing i x with
  | zero => rfl
  | succ n ih =>
    by_cases done : (a (i,x)).1.2 = true
    · simp only [stopFrom,body,done,ite_true,attach]
    simp only [stopFrom,body,done,Bool.false_eq_true,ite_false,ih,attach]

end GMP.Execution.Constants
