import FastLDMI.GuardRows.Build

/-! Exact replacement of the sparse matrix constructor. -/

namespace FastLDMI.GuardRows
open LDMI Gliding Finset Steps
open MM (Result)
open scoped Matrix

noncomputable section
variable {V U K : Type}

variable [Fintype V] [DecidableEq V] [Field K]

theorem build_cost (v : Axis V) (C : Finset V) (m : V → V) (A : Matrix V V K)
    (old : Scratch V K) : (build v C m A old).cost = (Cells.cross v C m A).cost := by
  simp only [build,Cells.cross,Cells.heads_val,groups_cost,blank_cost v K]
  let g := (groups v C m (Cells.hubs C m) old.bits (blank v).value).value
  let z := (Cells.zeroes v K).value
  have u : (lines v C m A g (blank v).value old).cost =
      (Cells.tab v (Cells.ifHere C (Cells.row A m (Cells.lists v C m).value z) z)).cost := by
    rw [lines,Cells.tab_if,Cells.tab_if]
    congr 1
    apply sum_congr rfl
    intro i _
    simp only [makeLine,Cells.row,g,Cells.copy_time,(groups_at v C m old.bits (m i)).1]
    rfl
  rw [u]
  rfl

theorem build_value (v : Axis V) (C : Finset V) (m : V → V) (A : Matrix V V K)
    (old : Scratch V K) :
    view (build v C m A old).value = (Cells.cross v C m A).value := by
  ext i j
  rw [view,Matrix.of_apply]
  conv_rhs =>
    simp only [Cells.cross,Cells.heads_val,Matrix.of_apply]
  let z := (Cells.zeroes v K).value
  let L := (Cells.lists v C m).value
  change _ = Cells.guard C m i (Cells.ifHere C (Cells.row A m L z) z i).value j
  rw [Cells.guard]
  by_cases p : i ∈ C
  · rw [Cells.ifHere_eq _ _ _ _ p]
    by_cases q : j ∈ L (m i)
    · have d := (selected v C m A old i j).mpr ⟨p,q⟩
      have h : j ∈ C ∧ m j ≠ m i := by
        have g := groups_at v C m old.bits (m i)
        exact (g.2 j).2 (g.1.symm ▸ q)
      rw [if_pos d,selected_value _ _ _ _ _ _ _ d,if_pos ⟨p,h⟩]
      exact (Cells.copy_on A i j z _ q).symm
    · have d := mt (selected v C m A old i j).mp (fun h => q h.2)
      rw [if_neg d,Cells.row]
      split
      · exact (copy_off A i j z _ q).symm
      · rfl
  · rw [if_neg (mt (selected v C m A old i j).mp (fun h => p h.1)),
      if_neg (fun h => p h.1)]

theorem cross_eq (v : Axis V) (C : Finset V) (m : V → V) (A : Matrix V V K)
    (old : Scratch V K) :
    expose (build v C m A old) = Cells.cross v C m A := by
  rw [expose,build_value,build_cost]

theorem cross_read (v : Axis V) (C : Finset V) (m : V → V) (A : Matrix V V K)
    (old : Scratch V K) (i j : V) :
    read (build v C m A old).value i j = Pulse.cell (Cells.cross v C m A).value i j := by
  rw [read_eq,build_value]

end
end FastLDMI.GuardRows
