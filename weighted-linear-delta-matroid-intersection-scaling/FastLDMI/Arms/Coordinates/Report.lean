import FastLDMI.Arms.Coordinates.Sparse

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.Coordinates
open Polar Dag Scalar

variable {I V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {d : Axis V} {h : V → V} {B : Matrix V V K} {s t u q : Finset V}
    {f r : V → K} {A : I → Site V K} {D E : Finset I} {v : V}
    {n m b : ℕ}

/-! # Printing the root mask, sparse parts and the unreached residue -/

structure Report (V K : Type) (n : ℕ) where
  labels : Fin n → Site V K
  live : Finset (Fin n)
  rest : Finset V

structure Report.OK (h : V → V) (B : Matrix V V K) (s : Finset V) (f : V → K)
    (r : Report V K n) : Prop where
  survey : Survey h B s f r.labels r.live
  left : ∀ j, j ∈ r.rest ↔ j ∈ s ∧ dark r.labels r.live j

def mask (n : ℕ) (test : Fin n → Measured Bool) : Measured (Finset (Fin n)) :=
  let m := table n test
  ⟨univ.filter (fun i => m.result i),m.time+steps [.read,.jump,.read,.write]⟩

def mark (R : Scan.State (Fin n) K) :=
  mask n (fun i =>
    ⟨decide (R.tag i = i ∧ R.mode i ≠ .off),steps [.read,.read,.jump,.read,.read,.jump,
      .read,.read,.jump,.read,.jump,.write]⟩)

def printSite (p : Fin n → V) (R : Scan.State (Fin n) K) (y : Fin n → K)
    (i : Fin n) : Measured (Site V K) :=
  let w := table n (fun j =>
    ⟨(if R.mode i = .pin then Star.unitVec K i else y) j,
      steps [.read,.read,.read,.jump,.read,.read,.jump,.read,.read,.write]⟩)
  let t := table n (fun j =>
    ⟨decide (R.tag j = i),steps [.read,.read,.read,.jump,.write]⟩)
  let z := select p t.result
  let e := scatter p w.result (List.finRange n)
  ⟨⟨z.result,p i,e.result⟩,w.time+t.time+z.time+e.time+steps [.read,.read,.jump,.read,
    .jump,.read,.jump,.read,.jump,.read,.write,.write,.write]⟩

def report (p : Fin n → V) (R : Scan.State (Fin n) K) (y : Fin n → K) :
    Measured (Report V K n) :=
  let v := mark R
  let t := table n (fun j =>
    ⟨decide (R.tag j ∉ v.result),steps [.read,.read,.read,.jump,.write]⟩)
  let l := table n (printSite p R y)
  let s := select p t.result
  ⟨⟨l.result,v.result,s.result⟩,v.time+t.time+l.time+s.time+
    steps [.read,.jump,.read,.jump,.read,.jump,.read,.jump,.read,.write,.write,.write]⟩

section
omit [Fintype V]

variable {p : Fin n → V} {R : Scan.State (Fin n) K} {y : Fin n → K}
    {G : Scan.Data (Fin n) K}

omit [Field K] in
theorem mark_eq (R : Scan.State (Fin n) K) :
    (mark R).result = ScanView.roots R := by
  simp [mark,mask,table_result,ScanView.roots]

theorem print_eq (e : Function.Injective p) (w : y = R.label G) (i : Fin n) :
    (printSite p R y i).result = lift p (ScanView.site G R i) := by
  simp [printSite,table_result,select_eq,scatter_result e,lift,ScanView.site,ScanView.zone,w]

theorem report_live (p : Fin n → V) (R : Scan.State (Fin n) K) (y : Fin n → K) :
    (report p R y).result.live = ScanView.roots R := mark_eq _

theorem report_labels (e : Function.Injective p) (w : y = R.label G) :
    (report p R y).result.labels = lift p ∘ ScanView.site G R := by
  funext i
  simp [report,table_result,print_eq e w]

theorem report_rest (p : Fin n → V) (R : Scan.State (Fin n) K) (y : Fin n → K) :
    (report p R y).result.rest =
      (univ.filter (fun i => R.tag i ∉ ScanView.roots R)).image p := by
  simp only [report,table_result,select_eq,mark_eq,decide_eq_true_eq]

theorem print_time (p : Fin n → V) (R : Scan.State (Fin n) K) (y : Fin n → K)
    (i : Fin n) : (printSite p R y i).time ≤ 80*(n+1) := by
  have q := select_time p (fun j => decide (R.tag j = i))
  simp only [printSite,table_result,table_time,steps,List.length_cons,List.length_nil,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,scatter_time,
    List.length_finRange]
  omega

theorem report_time (p : Fin n → V) (R : Scan.State (Fin n) K) (y : Fin n → K) :
    (report p R y).time ≤ 200*(n+1)^2 := by
  have u := table_bound _ (print_time p R y)
  have q := select_time p (fun j => decide (R.tag j ∉ (mark R).result))
  simp only [report,table_result,mark,mask,table_time,steps,List.length_cons,List.length_nil,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  rw [table_time] at u
  simp only [mark,mask,table_result] at q
  nlinarith

end

end FastLDMI.Arms.Coordinates
