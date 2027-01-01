import FastLDMI.Blocking.Pipe.Scalar.PointerPrice

/-! The weighted potential dominates the sum of actual visits, with a single partial group allowed at each depth. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
open MM (Result Bound tabulate Mat)
open Control
noncomputable section

namespace Numeric
variable {I X Y V W D K : Type} [Field K] [DecidableEq K] 
    {a b c i j k n t m r ε δ G C : ℕ}
    {g : Curve.Shape} {x : Curve.Schedule} {s : MM.Seed} {d : Curve.Sizes}


namespace Pointer
variable {A : Table n K} {loc : Fin n → Bool}
    {jobs : Finset (Fin n)} {p p' : CursorMap n} {q q' : Bins n}
    {width : ℕ} {xs ys : List (Fin n)}

def credits (jobs : Finset (Fin n)) (p : CursorMap n) := ∑ i ∈ jobs, p i

theorem credits_le (jobs : Finset (Fin n)) (p : CursorMap n) (k : ℕ) :
    credits jobs p ≤ potential jobs p k :=
  Finset.sum_le_sum (fun _ _ => Nat.le_add_right ..)

theorem potential_le (jobs : Finset (Fin n)) (p : CursorMap n) (k : ℕ) :
    potential jobs p k ≤ credits jobs p + jobs.card := by
  calc
    _ ≤ ∑ i ∈ jobs, (p i+1) := Finset.sum_le_sum (fun i _ => by
      rw [left];split <;> omega)
    _ = _ := by simp [credits,Finset.sum_add_distrib]

namespace Survey
variable {z : Survey n V W K}

theorem pass_cost (h : Cost z t δ) (v : Queued jobs p q k) :
    (z.pass k q p).cost*z.group+376000*t*credits jobs (z.pass k q p).value ≤
      376000*t*(potential jobs p k + k*z.group)+5*z.group := by
  induction k generalizing p q with
  | zero =>
    have w := Nat.mul_le_mul_left (376000*t) (credits_le jobs p 0)
    simp only [pass,Nat.zero_mul,Nat.add_zero]
    scalar_charges
  | succ k ih =>
    let ys := (z.find k q).value
    have m : Moved jobs p k ys := by
      unfold ys
      rw [find_eq h]
      exact v.moved
    have e := ih (v.next m)
    have t₀ := next_cost h q p k
    have a : (z.pass (k+1) q p).value =
        (z.pass k (registerAt q k ys).value (retire k ys p).value).value := by rw [pass]
    rw [a,spent v m]
    dsimp only [ys] at e ⊢
    simp only [Nat.add_mul,Nat.one_mul,Nat.mul_add] at e t₀ ⊢
    omega

end Survey

end Pointer

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
