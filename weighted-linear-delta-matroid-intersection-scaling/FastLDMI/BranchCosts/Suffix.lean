import FastLDMI.BranchCosts.Scatter

/-! A descending counter implements the full scatter, including empty input. -/

namespace FastLDMI.BranchCosts
open LDMI Steps Blocking.Tree Blocking.Tree.Tier
open Blocking.Route.Pipe.Memo.Conveyor.Scalar Control

open MM.Schur (Flags mask mem_mask)
noncomputable section
variable {n : ℕ}

/-- Used only to state the invariant. The runtime counter never creates
`List.finRange` or a suffix list. -/
def suffix (k : ℕ) (h : k ≤ n) : List (Fin n) :=
  List.ofFn (fun i : Fin k => ⟨n-k+i.val,by omega⟩)

theorem suffix_step (k : ℕ) (h : k+1 ≤ n) :
    suffix (k+1) h = ⟨n-(k+1),by omega⟩ :: suffix k (by omega) := by
  rw [suffix,List.ofFn_succ,suffix]
  congr 1
  apply congrArg List.ofFn
  funext i
  apply Fin.ext
  simp only [Fin.val_succ]
  omega

theorem suffix_full (n : ℕ) : suffix n le_rfl = List.finRange n := by
  rw [suffix,← List.ofFn_id]
  apply congrArg List.ofFn
  funext i
  exact Fin.ext (by simp)

/-- Recur on a single count. The successor frame runs after the recursive
call, hence the stores are in descending index order, matching the original
tail-first traversal. The empty case pays for a fresh all-false array. -/
def sweepRows (u : Rows n) (q : Flags n) : (k : ℕ) → k ≤ n → MM.Result (Flags n × ℕ)
  | 0,_ =>
    let a := Blocking.Route.Pipe.Memo.Conveyor.Scalar.Numeric.Activation.alloc n false
    ⟨(a.value,0),readNode 0 + formNode 0 + callWith 1 +
      (readNode 0 + callWith 2 + a.cost + produce 1) + pass1 + produce 2⟩
  | k+1,h =>
    let r := sweepRows u q k (by omega)
    let i : Fin n := ⟨n-(k+1),by omega⟩
    let v := tick u q i r.value
    ⟨v.value,r.cost + (descend.length + v.events.length)⟩

def view (r : MM.Result (Flags n × ℕ)) : MM.Result (Finset (Fin n) × ℕ) :=
  ⟨marked r.value,r.cost⟩

theorem sweepRows_eq (u : Rows n) (q : Flags n) (k : ℕ) (h : k ≤ n) :
    view (sweepRows u q k h) = (registered u).scatter (mask q) (suffix k h) := by
  induction k with
  | zero =>
    rw [suffix,List.ofFn_zero,Latch.scatter,writeSet,sweepRows]
    rfl
  | succ k ih =>
    rw [suffix_step,Latch.scatter,← ih,sweepRows]
    simp only [view,tick_value,tick_time]
    congr 1
    unfold marksPair
    split <;> split <;> scalar_charges

theorem scatter_eq (u : Rows n) (q : Flags n) :
    view (sweepRows u q n le_rfl) = (registered u).scatter (mask q) (List.finRange n) := by
  rw [sweepRows_eq,suffix_full]

end
end FastLDMI.BranchCosts
