import FastLDMI.CounterAudit.Slots
import FastLDMI.Window.Flight.Root

/-! Replace the length-driven square-root search by a descending register. -/

namespace FastLDMI.CounterAudit
open LDMI Steps
open MM (Result)
open scoped Matrix

noncomputable section
variable {V U W R T I K A B : Type}

open Gliding

/-- With the threshold and cursor in registers, test the current square.
The predecessor is computed even when this is the last trial. -/
def probe (d j : ℕ) : Evaluation (Bool × ℕ) :=
  let gate := decide (j*j ≤ d)
  let k := j-1
  ⟨(gate,k),[.load,.compare,.branch,.load,.load,.arithmetic,.load,.compare,
    .branch,.load,.arithmetic,.jump]⟩

theorem probe_ok (d j : ℕ) :
    (probe d j).Emits (decide (j*j ≤ d),j-1) 12 := ⟨rfl,rfl⟩

def search (d j : ℕ) : Evaluation ℕ :=
  if _h : j = 0 then ⟨0,[.load,.compare,.branch,.literal]⟩
  else
    let p := probe d j
    let a := if p.value.1 then (⟨j,[.load,.store]⟩ : Evaluation ℕ)
      else search d p.value.2
    ⟨a.value,p.events ++ a.events⟩
termination_by j
decreasing_by
  change j-1 < j
  omega

theorem search_ok (d j : ℕ) :
    (search d j).Emits (Flight.lookup d j).value (Flight.lookup d j).cost := by
  induction j with
  | zero =>
    rw [search,dif_pos rfl]
    exact ⟨rfl,rfl⟩
  | succ j ih =>
    rw [search,dif_neg (Nat.succ_ne_zero j),Flight.lookup]
    by_cases h : (j+1)*(j+1) ≤ d
    · simp only [probe,h,decide_true,if_true]
      exact ⟨rfl,rfl⟩
    simp only [probe,h,decide_false,Bool.false_eq_true,if_false,Nat.add_sub_cancel]
    refine ⟨ih.1,?_⟩
    change ((probe d (j+1)).events ++ (search d j).events).length =
      (Flight.lookup d j).cost + 12
    rw [List.length_append,(probe_ok _ _).2,ih.2,Nat.add_comm]

theorem counted_root (d : ℕ) :
    (search d d).value = d.sqrt ∧ (search d d).events.length ≤ 4 + 12*d := by
  obtain ⟨v,t⟩ := search_ok d d
  rw [v,t]
  simpa only [min_eq_right (Nat.sqrt_le_self d)] using Flight.lookup_ok d d

theorem probe_bound {j d n : ℕ} (hj : j ≤ d) (hd : d ≤ n+1) :
    j*j ≤ (n+1)^2 ∧ (probe d j).value.2 ≤ n := by
  rw [pow_two,(probe_ok d j).1]
  exact ⟨Nat.mul_le_mul (hj.trans hd) (hj.trans hd),show j-1 ≤ n by omega⟩

end
end FastLDMI.CounterAudit
