import FastLDMI.Execution.Candidates.Counter
import FastLDMI.Execution.Candidates.Cells
import FastLDMI.Execution.Candidates.Gather

/-! # Complete pivot normalization with single-entry arithmetic -/

open LDMI
namespace FastLDMI.Candidates
open MM (Result)
noncomputable section

variable {A K : Type} {n k : ℕ}
set_option synthInstance.maxSize 2100
set_option maxRecDepth 3200
set_option maxHeartbeats 260000

open MM (tabulate Bound)
open MM.Schur

variable [Field K]

/-- Two inputs to enter, moves to the next three row traversals
and the membership scan, eight record writes, transfer to the
last row traversal and two output fields. -/
def normalize (z : K → Bool) (cut : Bool) (pos : 0 < n) (x : Fin n → K)
    (q : Fin n → ℤ) (b : Flags n) (l : ℤ) :
    Result (Adapt.Stage K n × (Fin n → ℤ)) :=
  let h := (scan z pos q x).result
  let t := tabulate (Bound.given n) (fun j => eval (clip cut q h.value l x j))
  let v := tabulate (Bound.given n) (fun j => eval (ratio t.value h.value j))
  let r := tabulate (Bound.given n) (fun j => eval (delta v.value h.value j))
  let u := members b
  let a := Adapt.Stage.mk h.value t.value v.value r.value q l b u.value
  let c := tabulate (Bound.given n) (fun j => eval (update a q j))
  ⟨(a,c.value),1+1+h.cost+1+t.cost+1+v.cost+1+r.cost+1+u.cost+1+8+1+c.cost+2⟩

variable [DecidableEq K] {z : K → Bool}

theorem normalize_eq (h : ZeroOracle z) (cut : Bool) (pos : 0 < n) (x : Fin n → K)
    (q : Fin n → ℤ) (b : Flags n) (l : ℤ) :
    normalize z cut pos x q b l = Adapt.normalize cut pos x q b l := by
  obtain ⟨e,t⟩ := members_spec b
  simp only [normalize,scan_eq h,clip_exact,ratio_exact,delta_exact,update_exact,e,t]
  rfl

theorem normalize_cost (h : ZeroOracle z) (cut : Bool) (pos : 0 < n) (x : Fin n → K)
    (q : Fin n → ℤ) (b : Flags n) (l : ℤ) :
    (normalize z cut pos x q b l).cost = 37 + 83*n := by
  rw [normalize_eq h]
  simp only [Adapt.normalize,Adapt.pick_cost,MM.tabulate_uniform,
    (gather_spec b (List.finRange n)).2,List.length_finRange,MM.loopCost]
  omega

theorem normalize_valid (h : ZeroOracle z) (cut : Bool) (pos : 0 < n)
    {x : Fin n → K} (nx : x ≠ 0) (q : Fin n → ℤ) (b : Flags n) (l : ℤ) :
    let r := normalize z cut pos x q b l
    Adapt.AtRow cut x q b l r.value.1 ∧ r.value.2 = r.value.1.pay q ∧
      r.value.1.row r.value.1.hub ≠ 0 ∧ r.cost = 37 + 83*n := by
  obtain ⟨w,f,_⟩ := Adapt.normalize_spec cut pos q nx b l
  refine ⟨?_,?_,?_,normalize_cost h cut pos x q b l⟩
  · rw [normalize_eq h]; exact w
  · rw [normalize_eq h]; exact f
  · rw [normalize_eq h]; exact w.valid.1.1

end
end FastLDMI.Candidates
