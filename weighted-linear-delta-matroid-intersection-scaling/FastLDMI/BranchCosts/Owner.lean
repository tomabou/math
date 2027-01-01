import FastLDMI.Audit.Sites.Setup

/-! Keep just the paid base and the evaluated row handle of each TF owner. -/

namespace FastLDMI.BranchCosts
open LDMI Arms Arms.Dag Audit.Sites

variable {V K : Type} [DecidableEq V]

variable [Field K] {n : ℕ}
abbrev RowTable (n : ℕ) (K : Type) := Fin n → ℕ × (Fin n → K)

/-- `slot` writes the base and pivot. Read the pivot, enter `fillRows`,
then replace the expired pivot with the returned row pointer. -/
def startRow (n : ℕ) (B : Matrix V V K) (X : Arms.Site V K) (U : List (TF.Entry V K))
    (i : Fin n) : Measured (ℕ × (Fin n → K)) :=
  let c := TF.slot X.pivot i.val 0 U
  let t := fillRows n U (B c.result.pivot)
  ⟨(c.result.base,t.result),steps [.read,.jump,.write]+c.time+t.time⟩

/-- Each comparison uses a table lookup, a base read and a conditional
jump. On the live path use the first record for the two remaining reads.
The zero path has the same allowance. -/
def keepRow (M : RowTable n K) (i : Fin n) :=
  array n fun j =>
    let a := M j
    let b := M i
    let x := if a.1 < j.val then (if j.val < b.1 then a.2 i else 0) else 0
    Measured.mk x (steps [.read,.read,.jump,.read,.read,.jump,.read,.read])

/-- Pass the already read base to the tag emitter. -/
def rowLabel (M : RowTable n K) (i : Fin n) : Option (Fin n × Fin n) :=
  let b := (M i).1
  if h : b < i.val then some (⟨b,h.trans i.isLt⟩,i) else none

def flatSetup (n : ℕ) (B : Matrix V V K) (X : Arms.Site V K) (U : List (TF.Entry V K)) :=
  let b := fillRows n U X.normal
  let M := array n (startRow n B X U)
  let C := array n (keepRow M.result)
  let l := tags n (rowLabel M.result) []
  Measured.mk ((b.result,C.result),l.result)
    (steps [.read,.write,.write]+b.time+M.time+C.time+l.time)

omit [DecidableEq V] in
theorem keepRow_eq (M : Fin n → TF.Cell V × (Fin n → K)) (i : Fin n) :
    keepRow (fun j => ((M j).1.base,(M j).2)) i = maskRow n M i := by
  rw [keepRow,maskRow]
  congr 1
  funext j
  simp only [← ite_and]

omit [DecidableEq V] in
theorem flatSetup_eq (n : ℕ) (B : Matrix V V K) (X : Arms.Site V K)
    (U : List (TF.Entry V K)) : flatSetup n B X U = TF.setup n B X U := by
  rw [← setup_exact]
  let M := array n (owner n B X U)
  have t : array n (startRow n B X U) =
      ⟨fun i => ((M.result i).1.base,(M.result i).2),M.time⟩ := by
    simp only [M,array_exact]
    rfl
  simp only [flatSetup,setupRows,t,funext (keepRow_eq M.result)]
  rfl

end FastLDMI.BranchCosts
