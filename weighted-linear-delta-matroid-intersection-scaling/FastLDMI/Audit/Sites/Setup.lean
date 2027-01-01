import FastLDMI.Audit.Sites.Loops

/-!
Expand the aggregate in TF.setup. One loop allocates one owner and
one evaluated row per address, including caps. A second loop creates
each masked entry by testing the two scalar indices. A final pass
builds the tag list. Every row, mask and tag is charged in these loops.
-/

open Matrix Finset LDMI
namespace FastLDMI.Audit.Sites
open Arms Arms.Dag

variable {V K : Type} [DecidableEq V] [Field K] {d : Axis V}
    {s u : Finset V} {h : V → V} {B : Matrix V V K} {f : V → K}
    {n k j m : ℕ}

open Arms.TF
def owner (n : ℕ) (B : Matrix V V K) (X : Site V K) (U : List (Entry V K))
    (i : Fin n) : Measured (Cell V × (Fin n → K)) :=
  let c := slot X.pivot i.val 0 U
  let t := fillRows n U (B c.result.pivot)
  ⟨(c.result,t.result),steps [.read,.jump,.write]+c.time+t.time⟩

def maskRow (n : ℕ) (M : Fin n → Cell V × (Fin n → K)) (i : Fin n) :=
  array n (fun j =>
    let v := M j
    let u := M i
    Measured.mk (if v.1.base < j.val ∧ j.val < u.1.base then v.2 i else 0)
      (steps [.read,.read,.jump,.read,.read,.jump,.read,.read]))

omit [DecidableEq V] in
theorem maskRow_exact (n : ℕ) (M : Fin n → Cell V × (Fin n → K)) (i : Fin n) :
    maskRow n M i =
      ⟨fun j => if (M j).1.base < j.val ∧ j.val < (M i).1.base then (M j).2 i else 0,
       2+n*12⟩ := by
  rw [maskRow,array_exact]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  rfl

def setupRows (n : ℕ) (B : Matrix V V K) (X : Site V K) (U : List (Entry V K)) :=
  let b := fillRows n U X.normal
  let M := array n (owner n B X U)
  let C := array n (maskRow n M.result)
  let l := tags n (labelOf fun i => (M.result i).1) []
  (⟨((b.result,C.result),l.result),
     steps [.read,.write,.write]+b.time+M.time+C.time+l.time⟩ :
     Measured (Board (Fin n) K × List (Fin n × Fin n)))

omit [DecidableEq V] in
theorem setup_exact (n : ℕ) (B : Matrix V V K) (X : Site V K) (U : List (Entry V K)) :
    setupRows n B X U = setup n B X U := by
  simp only [setupRows,array_exact,tags_exact,List.append_nil,maskRow_exact,
    owner,fill_exact,setup,cells,headCost,maskCost,steps,List.length_cons,List.length_nil]
  congr 1
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    smul_eq_mul]
  ring

end FastLDMI.Audit.Sites
