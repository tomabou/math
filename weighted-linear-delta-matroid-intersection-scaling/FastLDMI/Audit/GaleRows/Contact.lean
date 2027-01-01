import FastLDMI.Audit.GaleRows.Patch
import FastLDMI.Scan.Code.Contact
import FastLDMI.Execution.Steps.Scan

/-! Both guarded fetches of the corrected contact computation. -/

namespace FastLDMI.Audit.GaleRows
open LDMI Steps
noncomputable section

variable {V K : Type} [DecidableEq V] [Field K]

open Scan.Machine

def probe (a : Evaluation (Input V K)) (i j : Evaluation V) : Evaluation K :=
  let z := lookup a.value.page i.value j.value
  ⟨z.value,a.events ++ [.load] ++ i.events ++ [.store] ++ j.events ++ [.store,.jump] ++
    z.events⟩

def subtractProduct (u c v : Evaluation K) : Evaluation K :=
  ⟨u.value - c.value * v.value,
    u.events ++ c.events ++ v.events ++ [.store,.store,.jump,.field,.store,.store,.jump,.field]⟩

variable [DecidableEq K] {A : Type} {d : Axis V} {i j b : A → V} {z : A → K}
  {f : A → Scan.Data V K} {n m l t w : ℕ}

theorem probe_exact (p : Code d K n f) (q : Code d K m i) (y : Code d K l j) (u : A)
    (a : Evaluation (Input V K)) (h : expose a.value = f u) (r : a.events.length = p.time u) :
    (probe a (runScan q u) (runScan y u)).Emits ((f u).B (i u) (j u)) ((p.entry q y).time u) := by
  have v := scan_entry a.value.page d p q y u (congrArg Scan.Data.B h)
  obtain ⟨ei,wi⟩ := scan_exact q u
  obtain ⟨ej,wj⟩ := scan_exact y u
  simp only [probe,Evaluation.Emits,ei,ej,List.length_append,List.length_cons,List.length_nil,
    r,wi,wj,six]
  refine ⟨v.1,?_⟩
  rw [v.2,read_eq,Pulse.cell_time]
  omega

def corrected (a : Evaluation (Input V K)) (q : Code d K m i) (y : Code d K l j)
    (e : Code d K t b) (c : Code d K w z) (u : A) : Evaluation K :=
  subtractProduct (probe a (runScan q u) (runScan y u)) (runScan c u)
    (probe a (runScan q u) (runScan e u))

theorem corrected_exact (p : Code d K n f) (q : Code d K m i) (y : Code d K l j)
    (e : Code d K t b) (c : Code d K w z) (u : A)
    (a : Evaluation (Input V K)) (h : expose a.value = f u) (r : a.events.length = p.time u) :
    (corrected a q y e c u).Emits ((f u).B (i u) (j u) - z u * (f u).B (i u) (b u))
      ((p.cell q y e c).time u) := by
  obtain ⟨v₁,w₁⟩ := probe_exact p q y u a h r
  obtain ⟨v₂,w₂⟩ := probe_exact p q e u a h r
  obtain ⟨v₃,w₃⟩ := scan_exact c u
  simp only [corrected,subtractProduct,Evaluation.Emits,v₁,v₂,v₃,
    List.length_append,List.length_cons,List.length_nil,w₁,w₂,w₃,true_and]
  simp only [Code.cell,Code.sub,Code.mul,Code.binary,Code.use,Code.time,Atom.time]
  omega

end
end FastLDMI.Audit.GaleRows
