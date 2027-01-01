import FastLDMI.Arms.Dag.Publish

/-! # On-line scalar evaluation. No test is made on the probe. -/
namespace FastLDMI.Arms.Dag

variable {I K : Type} [Field K] (ρ : I → K)

def Term.compute : Term I K → Measured K
  | read i => ⟨ρ i,steps [.read,.jump,.read,.read]⟩
  | mix a x b y =>
    let p := x.compute
    let q := y.compute
    ⟨a*p.result+b*q.result,
      steps [.read,.jump,.read,.read,.read,.read,.jump,.jump,.mul,.mul,.add]+p.time+q.time⟩

theorem Term.compute_spec (x : Term I K) :
    (x.compute ρ).result = x.val ρ ∧ (x.compute ρ).time ≤ 11*x.size := by
  induction x with
  | read => simp [compute,steps,val,size]
  | mix a x b y p q =>
    simp only [compute,steps,List.length_cons,List.length_nil,p.1,q.1,val,size,true_and]
    omega

def evaluate : List (Label I K) → Measured (List K)
  | [] => ⟨[],steps [.read,.jump,.write]⟩
  | u :: l =>
    let p := u.2.f.compute ρ
    let q := evaluate l
    ⟨p.result :: q.result,
      steps [.read,.jump,.read,.read,.read,.read,.jump,.jump,.write,.write,.write]+p.time+q.time⟩

theorem evaluate_spec (l : List (Label I K)) :
    (evaluate ρ l).result = l.map (fun u => u.2.f.val ρ) ∧
      (evaluate ρ l).time ≤ 11*Work l + 3 := by
  induction l with
  | nil => simp [evaluate,steps,Work]
  | cons v l ih =>
    obtain ⟨a,b⟩ := v.2.f.compute_spec ρ
    simp only [evaluate,steps,List.length_cons,List.length_nil,a,ih.1,List.map_cons,true_and]
    rw [show Work (v :: l) = (v.2.f.size+1) + Work l from rfl]
    omega

end FastLDMI.Arms.Dag
