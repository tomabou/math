import FastLDMI.Blocking.Pipe.Scalar.Lane
import FastLDMI.Audit.Peak.Prepare

/-!
# Both orientations of an activation lane

The high-level guards `test1` choose the loop continuation by testing one
counter. A push allocates the next node and writes two fields. For the
rising counter `j`, the decreasing parameter `k` is just its termination
measure `n-j`; the executed test is `j<n`. No reversal pass is required.
-/
namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Numeric.Activation.Enumerate
open FastLDMI.Steps Lite.PeakAudit
variable {n k j : ℕ}

def descending : (k : ℕ) → k ≤ n → List (Fin n) → Evaluation (List (Fin n))
  | 0,_,a => ⟨a,[.compare]⟩
  | k+1,h,a =>
    let q := descending k (Nat.le_of_succ_le h) (⟨k,h⟩ :: a)
    ⟨q.value,[.compare,.index,.allocate,.store,.store] ++ q.events⟩

theorem descending_ok (h : k ≤ n) (a : List (Fin n)) :
    (descending k h a).Emits (headKeys h ++ a) (1+k*5) := by
  induction k generalizing a with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    obtain ⟨e,w⟩ := ih (Nat.le_of_succ_le h) (⟨k,h⟩ :: a)
    rw [head_succ,List.append_assoc]
    simp only [descending,Evaluation.Emits,e,w,List.length_append,
      List.length_cons,List.length_nil]
    exact ⟨rfl,by omega⟩

def ascending : (k j : ℕ) → j+k = n → List (Fin n) → Evaluation (List (Fin n))
  | 0,_,_,a => ⟨a,[.compare]⟩
  | k+1,j,h,a =>
    let q := ascending k (j+1) (by omega) (⟨j,by omega⟩ :: a)
    ⟨q.value,[.compare,.index,.allocate,.store,.store] ++ q.events⟩

theorem ascending_ok (h : j+k = n) (a : List (Fin n)) (m : a = (headKeys (n:=n) (k:=j) (by omega)).reverse) :
    (ascending k j h a).Emits (List.finRange n).reverse (1+k*5) := by
  induction k generalizing j a with
  | zero =>
    simp only [Nat.add_zero] at h
    subst j a
    simp [ascending,Evaluation.Emits,headKeys]
  | succ k ih =>
    have r : j+1 ≤ n := by omega
    obtain ⟨e,w⟩ := ih (j:=j+1) (by omega) (⟨j,r⟩ :: a)
      (by rw [head_succ,List.reverse_append,m]; rfl)
    simp only [ascending,Evaluation.Emits,e,w,List.length_append,
      List.length_cons,List.length_nil]
    exact ⟨trivial,by omega⟩

def start (n : ℕ) (up : Bool) : Evaluation (List (Fin n)) :=
  let t := if up then descending n le_rfl [] else ascending n 0 (Nat.zero_add n) []
  ⟨t.value,[.branch,.literal] ++ t.events⟩

theorem start_ok (n : ℕ) (up : Bool) :
    (start n up).Emits (lane n up).value (lane n up).cost := by
  rw [lane_time]
  cases up with
  | false =>
    obtain ⟨e,c⟩ := ascending_ok (Nat.zero_add n) [] rfl
    simp [start,Evaluation.Emits,lane,e,c]
    omega
  | true =>
    obtain ⟨e,c⟩ := descending_ok (n:=n) (k:=n) le_rfl []
    simp [start,Evaluation.Emits,lane,e,c,headKeys]
    omega

end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Numeric.Activation.Enumerate
