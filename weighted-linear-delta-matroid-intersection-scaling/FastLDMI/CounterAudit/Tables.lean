import FastLDMI.CounterAudit.Positions

/-! Nine local ticks per entry give a direct countdown and store in the MM array language. -/

namespace FastLDMI.CounterAudit
open Arms Arms.DNS
open Arms.Dag (Measured)
open scoped Matrix

noncomputable section
namespace Sizes
variable {V W U T A B K : Type}

open Arms.Coordinates

variable {n : ℕ}

private def overhead : List Steps.Event := [.load,.jump,.load,.load,.jump,.store]

def issue (k : Fin n → Measured A) (i : Fin n) : MM.Result A :=
  let y := k i
  ⟨y.result,y.time+overhead.length⟩

def fillTable (n : ℕ) (k : Fin n → Measured A) : Measured (Fin n → A) :=
  let y := MM.tabulate (.given n) (issue k)
  ⟨y.value,y.cost⟩

private theorem elapsed (k : Fin n → Measured A) (l : List (Fin n)) :
    MM.visits (fun i => (issue k i).cost) l = 1 + 9*l.length + (l.map (fun i => (k i).time)).sum := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [MM.visits,ih,List.length_cons,List.map_cons,List.sum_cons]
    change 1 + ((k i).time+6) + 1 + 1 + _ = _
    omega

theorem fillTable_ok (n : ℕ) (k : Fin n → Measured A) :
    fillTable n k = table n k := by
  have e := elapsed k (List.finRange n)
  have h : (List.finRange n).toFinset = Finset.univ := by ext; simp
  rw [List.length_finRange, ← List.sum_toFinset _ (List.nodup_finRange n), h] at e
  have c := table_time k
  apply congrArg₂ Measured.mk
  · simp only [MM.tabulate,MM.vec_get,table_result,issue]
  simp only [MM.tabulate,MM.vec_get]
  omega

end Sizes
end
end FastLDMI.CounterAudit
