import FastLDMI.Execution.Candidates.Step
import FastLDMI.Audit.Field.Counter

/-! # Eliminate the implicit index list in the reduction of candidates -/

open LDMI
namespace FastLDMI.Candidates
open MM (Result)
noncomputable section

variable {A K : Type} {n k : ℕ}
set_option synthInstance.maxSize 2100
set_option maxRecDepth 3200
set_option maxHeartbeats 260000

open Audit.FieldCheck.Counter (order order_succ order_all)

/-- The previous selection is retained in a scalar. Each pass of
the counter visits the index obtained by its own decrement. -/
def down (z : K → Bool) (q : Fin n → ℤ) (x : Fin n → K) :
    (k : ℕ) → k ≤ n → Fin n → Trace n
  | 0, _, j => ⟨j,[.test 0]⟩
  | i+1, h, j =>
    let t := step z q x ⟨i,h⟩ j
    let r := down z q x i (Nat.le_of_succ_le h) t.selected
    ⟨r.selected, [.test (i+1),.pred (i+1)] ++ t.events ++ r.events⟩

def scan (z : K → Bool) (pos : 0 < n) (q : Fin n → ℤ) (x : Fin n → K) : Trace n :=
  let a := down z q x n le_rfl ⟨0,pos⟩
  ⟨a.selected,.init :: a.events⟩

theorem down_size (z : K → Bool) (q : Fin n → ℤ) (x : Fin n → K) (h : k ≤ n) (j : Fin n) :
    (down z q x k h j).events.length = 1 + 19*k := by
  induction k generalizing j with
  | zero => rfl
  | succ i ih =>
    simp only [down,List.length_append,List.length_cons,List.length_nil,step_count,ih]
    omega

variable [Field K] [DecidableEq K] {z : K → Bool}

theorem down_value (t : ZeroOracle z) (pos : 0 < n) (q : Fin n → ℤ) (x : Fin n → K)
    (h : k ≤ n) (l : List (Fin n)) :
    (down z q x k h (Adapt.pick pos q x l).value).selected =
      (Adapt.pick pos q x (order h ++ l)).value := by
  induction k generalizing l with
  | zero => rfl
  | succ i ih =>
    rw [order_succ,List.append_assoc,List.singleton_append,down]
    have b : (step z q x ⟨i,h⟩ (Adapt.pick pos q x l).value).selected =
        (Adapt.pick pos q x (⟨i,h⟩ :: l)).value := by
      rw [step_value t]
      conv => rhs; rw [Adapt.pick]
    dsimp only
    rw [b]
    exact ih (Nat.le_of_succ_le h) _

theorem scan_eq (t : ZeroOracle z) (pos : 0 < n) (q : Fin n → ℤ) (x : Fin n → K) :
    (scan z pos q x).result = Adapt.pick pos q x (List.finRange n) := by
  have e := down_value t pos q x le_rfl []
  rw [order_all,List.append_nil] at e
  have b := Adapt.pick_cost pos q x (List.finRange n)
  generalize hr : Adapt.pick pos q x (List.finRange n) = r at b e ⊢
  cases r
  dsimp only at b e
  simp only [Trace.result,scan,MM.Result.mk.injEq,List.length_cons,down_size]
  exact ⟨e,by rw [List.length_finRange] at b; omega⟩

end
end FastLDMI.Candidates
