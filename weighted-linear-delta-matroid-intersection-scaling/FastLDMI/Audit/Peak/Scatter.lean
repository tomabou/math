import FastLDMI.Audit.Peak.Rows

/-!
# Sparse write pass

The list is represented by a nullable pointer and two-field cells.
A single branch tests the pointer, then two loads give the slot and
the next pointer. Every iteration performs one scalar write. The
initial array may have any contents. Its complement is unchanged.
-/
namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.PeakAudit
open LDMI Micro Arms.Dag Spool Control FastLDMI.Steps
noncomputable section

variable {I K : Type} [LinearOrder I] {H : Finset I}
    (p : I → Evaluation K) (old : I → K)

def scatter : List I → Evaluation (I → K)
  | [] => ⟨old,[.branch,.jump]⟩
  | i::is =>
    let t := scatter is
    let u := p i
    ⟨Function.update t.value i u.value,[.branch,.load,.load] ++ t.events ++ u.events ++
      [.store,.jump]⟩

theorem scatter_read (l : List I) (i : I) : (scatter p old l).value i =
    if i ∈ l then (p i).value else old i := by
  induction l with
  | nil => simp [scatter]
  | cons j l ih =>
    by_cases h : i = j
    · subst i; simp [scatter]
    simp [scatter,h,ih]

theorem scatter_bound (l : List I) (t : ℕ)
    (h : ∀ i ∈ l, (p i).events.length ≤ t) :
    (scatter p old l).events.length ≤ 2 + l.length * (5+t) := by
  induction l with
  | nil => simp [scatter]
  | cons i l ih =>
    have u := ih (fun j m => h j (List.mem_cons_of_mem _ m))
    have r := h i (List.mem_cons_self ..)
    rw [scatter]
    simp only [List.length_append,List.length_cons,List.length_nil,Nat.succ_mul]
    omega

def Copies (H : Finset I) (p : Evaluation (I → K)) (z : MM.Result (I → K)) :=
  (∀ i, p.value i = if i ∈ H then z.value i else old i) ∧
  p.events.length ≤ z.cost

theorem Copies.read {old : I → K} {p : Evaluation (I → K)} {z : MM.Result (I → K)}
    (s : Copies old H p z) (i : I) (m : i ∈ H) : p.value i = z.value i :=
  (s.1 i).trans (if_pos m)

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.PeakAudit
