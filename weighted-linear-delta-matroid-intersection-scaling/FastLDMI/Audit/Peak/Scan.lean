import FastLDMI.Blocking.Pipe.Tier.LiteObserve
import FastLDMI.Execution.Steps.Events

/-!
# Observation on the stored row inventory

The implementation `scan` has no price argument. It runs the actual
predicate at each visited address and compares the two resident integer
keys if there are two candidates. In particular the selection procedure
never builds a filtered set or reads the length of its input list.
-/
namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.PeakAudit
open LDMI Micro Arms.Dag Spool Control FastLDMI.Steps
noncomputable section

variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {H : Finset I} {i k : I} {x y : I → K}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X}

variable {A : Type}

def Within (p : Evaluation A) (q : MM.Result A) :=
  p.value = q.value ∧ p.events.length ≤ q.cost

def prefer (o : Arms.Dag.Order I) (i : I) (allow : Bool) (best : Option I) :
    Evaluation (Option I) :=
  if allow then
    match best with
    | none => ⟨some i,[.branch,.tag,.branch,.store]⟩
    | some j =>
      ⟨if o.key j < o.key i then some i else best,
        [.branch,.tag,.branch,.load,.fetch,.fetch,.compare,.branch,.store]⟩
  else ⟨best,[.branch,.load]⟩

theorem prefer_ok (o : Arms.Dag.Order I) (i : I) (best : Option I) (b : Bool)
    (h : i ∈ H ↔ b) :
    (prefer o i b best).value = consider H i best ∧
      (prefer o i b best).events.length ≤ 9 := by
  cases b <;> cases best <;> simp [prefer,consider,h,o.increasing.lt_iff_lt]

def loop (o : Arms.Dag.Order I) (p : I → Evaluation Bool) :
    List I → Evaluation (Option I)
  | [] => ⟨none,[.tag,.branch,.literal]⟩
  | i::is =>
    let t := loop o p is
    let a := p i
    let h := prefer o i a.value t.value
    ⟨h.value,[.tag,.branch,.load,.load,.jump] ++ t.events ++ a.events ++ h.events ++ [.jump]⟩

def scan (o : Arms.Dag.Order I) (p : I → Evaluation Bool) (l : List I) :=
  let u := loop o p l
  (⟨u.value,[.load,.load,.load,.jump] ++ u.events⟩ : Evaluation (Option I))

theorem loop_ok (o : Arms.Dag.Order I) (p : I → Evaluation Bool) (l : List I)
    {t : ℕ} (h : ∀ i ∈ l, (i ∈ H ↔ (p i).value) ∧ (p i).events.length + 2 ≤ t) :
    (loop o p l).value = selectTop H l ∧
    (loop o p l).events.length ≤ 3+l.length*(13+t) := by
  induction l with
  | nil => exact ⟨rfl,by simp [loop]⟩
  | cons i l ih =>
    obtain ⟨v,c⟩ := ih (fun j m => h j (List.mem_cons_of_mem _ m))
    obtain ⟨k,g⟩ := h i (List.mem_cons_self ..)
    obtain ⟨u,b⟩ := prefer_ok o i (loop o p l).value _ k
    rw [loop,selectTop]
    refine ⟨u.trans (by rw [v]),?_⟩
    simp only [List.length_append,List.length_cons,List.length_nil,Nat.succ_mul]
    omega

theorem scan_ok (o : Arms.Dag.Order I) (H : Finset I) (p : I → Evaluation Bool)
    (f : I → Bool) {t : ℕ} (h : ∀ i ∈ H, (p i).value = f i ∧ (p i).events.length+2 ≤ t) :
    Within (scan o p (entries o H)) (inspectAt o H f t) := by
  have h' (i : I) (m : i ∈ entries o H) :
      (i ∈ H.filter (fun j => f j) ↔ (p i).value) ∧ (p i).events.length+2 ≤ t := by
    have j : i ∈ H := by
      simp only [entries,List.mem_filter,decide_eq_true_eq] at m
      exact m.2
    exact ⟨by simp [j,(h i j).1],(h i j).2⟩
  obtain ⟨u,c⟩ := loop_ok o p _ h'
  refine ⟨u,?_⟩
  have s (n : ℕ) : scanCost n t = 11+n*(13+t) := by
    simp only [scanCost,readNode,fields,callWith,produce,fetch1,test1,pass1,
      sendArgs,returnArgs,store1]
    ring
  simp only [scan,inspectAt,s,List.length_append,List.length_cons,List.length_nil]
  omega

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.PeakAudit
