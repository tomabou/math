import FastLDMI.Audit.TrimRows.Table
import FastLDMI.Audit.FixedFrames.Search

/-! The shortest-path call consumes the table returned by the row pass. Its time uses that same table, the preceding pruning frame and the actual continuation selected by the shortest-path answer. -/

namespace FastLDMI.Audit.TrimRows
open LDMI Blocking MM
open scoped Matrix
noncomputable section

variable {T I K A : Type} [DecidableEq T] [DecidableEq I] [Fintype T] [Fintype I]
    [Field K] [DecidableEq K]

open FixedFrames

theorem dispatch_eq (c : Device T I) (M : Table T I K) (live : Finset T) :
    (materialize c.tt c.ii M live).result = dispatch c (.trim M live) :=
  materialize_eq c.tt c.ii M live

def search (c : Device T I) (M : Table T I K) (live : Finset T) (cap : ℕ) :
    Result (Option (Fixed.Move T I)) :=
  let x := (materialize c.tt c.ii M live).result
  let w := dimensions c
  let a := issue c (.shortest x.value)
  let z := finish c cap w.1 a.value
  ⟨z.value,bill (K:=K) c (steps pruneOps) + x.cost +
    bill c (steps w.2 ++ steps launch ++ a.events ++ steps (inspect a.value) ++ z.events)⟩

theorem search_eq (c : Device T I) (M : Table T I K) (live : Finset T) (cap : ℕ) :
    search c M live cap = Fixed.search c.g c.tt c.ii M live cap := by
  rw [← FixedFrames.search_ok]
  simp only [search,dispatch_eq,FixedFrames.search,Trace.result,bill_append,bill_issue,
    issue_val,Nat.add_assoc]

theorem search_paid (c : Device T I) (M : Table T I K) (live : Finset T) (cap : ℕ) :
    work c.tt c.ii ≤ (search c M live cap).cost := by
  simp only [search,Run.result,materialize_cost]
  exact (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)

end
end FastLDMI.Audit.TrimRows
