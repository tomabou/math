import FastLDMI.CounterAudit.Slots
import FastLDMI.Window.Ruler.Seek

/-! The scalar cap is a trial value. Dimensions supply the fuel and bound the search cursor. -/

namespace FastLDMI.CounterAudit
open LDMI Steps
open MM (Result)
open scoped Matrix

noncomputable section
variable {V U W R T I K A B : Type}

open Gliding

def stop (k n j : ℕ) : Evaluation Bool :=
  let a := decide (k ≤ j)
  let b := decide (n+1 ≤ j)
  ⟨a || b,[.load,.load,.compare,.load,.literal,.arithmetic,.load,.compare,.arithmetic,.branch]⟩

theorem stop_ok (k n j : ℕ) :
    (stop k n j).Emits (decide (k ≤ j ∨ n+1 ≤ j)) 10 := by
  refine ⟨?_,rfl⟩
  simp [stop]

def again (x j : ℕ) : Evaluation Bool :=
  ⟨decide (x < j),[.load,.load,.compare,.branch]⟩

def advance (f j : ℕ) : Evaluation (ℕ × ℕ) :=
  ⟨(f-1,j+j),[.load,.literal,.arithmetic,.store,.load,.load,.arithmetic,.store,.jump]⟩

theorem advance_bound {k n j f : ℕ} (e : (stop k n j).value = false) :
    (advance (f+1) j).value.1 = f ∧ (advance (f+1) j).value.2 ≤ 2*n ∧
      (advance (f+1) j).value.2 ≤ 2*k := by
  rw [(stop_ok _ _ _).1,decide_eq_false_iff_not] at e
  simp only [advance]
  omega

def seek (ask : ℕ → Result ℕ) (k n : ℕ) : ℕ → ℕ → Result ℕ
  | 0,_ =>
    let a := ask k
    ⟨a.value,a.cost+6⟩
  | f+1,j =>
    let h := stop k n j
    if h.value then
      let a := ask k
      ⟨a.value,a.cost+(10+h.events.length)⟩
    else
      let a := ask j
      let u := again a.value j
      if u.value then
        ⟨a.value,a.cost+(16+h.events.length+u.events.length)⟩
      else
        let d := advance (f+1) j
        let b := seek ask k n d.value.1 d.value.2
        ⟨b.value,a.cost+b.cost+(17+h.events.length+u.events.length+d.events.length)⟩

theorem seek_ok (ask : ℕ → Result ℕ) (k n f j : ℕ) :
    seek ask k n f j = Ruler.seek ask k n f j := by
  induction f generalizing j with
  | zero => rfl
  | succ f ih =>
    rw [seek,Ruler.seek]
    simp only [(stop_ok k n j).1,again,decide_eq_true_eq]
    by_cases h : k ≤ j ∨ n+1 ≤ j
    · rw [if_pos h,if_pos h]
      rfl
    rw [if_neg h,if_neg h]
    by_cases q : (ask j).value < j
    · rw [if_pos q,if_pos q]
      rfl
    rw [if_neg q,if_neg q]
    simp only [advance,Nat.add_sub_cancel,ih]
    rfl

end
end FastLDMI.CounterAudit
