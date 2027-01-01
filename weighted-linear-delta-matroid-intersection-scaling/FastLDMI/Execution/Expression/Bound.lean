import FastLDMI.Execution.Expression.Trace
import FastLDMI.Execution.Expression.Programs

/-! Return the actual outputs with the quadratic event bound. This applies to both digit constructors on every input, without any matrix validity precondition. -/

namespace FastLDMI.Steps
open Numeric Numeric.Entry Numeric.Entry.Code Evaluation
variable {K A B C I V T : Type} [Field K] {m n k : ℕ} {f : A → B}

variable {i : ℕ}

theorem first_entry (K : Type) [Field K] (h : 0 < m) (pos : 0 < n)
    (fits : width m i ≤ n) (x : First.Input i K) :
    let u := runEntry (First.program K i h) x
    u.value = First.result h x ∧ u.events.length ≤ 50000*n^2 ∧
      Event.divide ∉ u.events ∧ Event.zero ∉ u.events := by
  have r := entry_exact (First.program K i h) x
  have t := runEntry_ring _ (first_ring K i h) x
  exact ⟨r.1,r.2.trans_le (First.time K h pos fits x),t.excludes⟩

theorem carry_entry (K : Type) [Field K] (pos : 0 < n)
    (fits : width m i ≤ n) (x : Carry.Input m i K) :
    let u := runEntry (Carry.program K m i) x
    u.value = Carry.result x ∧ u.events.length ≤ 50000*n^2 ∧
      Event.divide ∉ u.events ∧ Event.zero ∉ u.events := by
  have r := entry_exact (Carry.program K m i) x
  have t := runEntry_ring _ (carry_ring K m i) x
  exact ⟨r.1,r.2.trans_le (Carry.time K pos fits x),t.excludes⟩

end FastLDMI.Steps
