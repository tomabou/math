import Rank2.Synth.Table
import Mathlib.Data.List.FinRange

/-! Exhaustive finite lists of support masks, reports and permitted
operand tags. None of these constructions requires a choice of ordering. -/
set_option autoImplicit false
namespace Rank2.Synth
open Audit

variable {n p m d w : ℕ}

namespace TreeList

def bits : List Bool := [false,true]

@[simp] theorem mem_bits (b : Bool) : b ∈ bits := by
  cases b <;> simp [bits]

def masks : (m : ℕ) → List (Support m)
  | 0 => [Fin.elim0]
  | m+1 => bits.flatMap fun b => (masks m).map fun v => Fin.cons b v

@[simp] theorem mem_masks (s : Support m) : s ∈ masks m := by
  induction m with
  | zero =>
    rw [masks,List.mem_singleton]
    exact funext fun i => Fin.elim0 i
  | succ m ih =>
    rw [masks,List.mem_flatMap]
    refine ⟨s 0,mem_bits _,List.mem_map.mpr ⟨fun i => s i.succ,ih _,?_⟩⟩
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => simp

def reports (n p m : ℕ) : List (Report n p m) :=
  (List.finRange (min n p + 1)).flatMap fun r => (masks m).map fun s => (r,s)

@[simp] theorem mem_reports (r : Report n p m) : r ∈ reports n p m :=
  List.mem_flatMap.mpr ⟨r.1,List.mem_finRange _,List.mem_map.mpr ⟨r.2,mem_masks _,rfl⟩⟩

def operators (w : ℕ) : List Arith :=
  ([.add,.sub,.mul,.div] : List Arith).filter fun o => decide (o.cost ≤ w)

@[simp] theorem mem_operators (o : Arith) (w : ℕ) :
    o ∈ operators w ↔ o.cost ≤ w := by
  rw [operators,List.mem_filter,decide_eq_true_eq]
  exact and_iff_right (by cases o <;> simp)

theorem positive (o : Arith) : 0 < o.cost := by cases o <;> decide

end TreeList
end Rank2.Synth
