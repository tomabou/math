import FastLDMI.Odd.Group.Family

/-!
# Materializing one group

Each slot contains its sorted request indices and an output row
table in that order. Inactive slots have zero rows and zero axes.
-/

namespace FastLDMI.Odd.Group
open Matrix Finset LDMI Polar MM MM.Schur
open scoped Matrix
noncomputable section

variable {K : Type} [Field K] {d p m r n : ℕ}
  {S : Fin p → Flags d} {i j k : Fin p} {x : Fin d} {D : Flags d}
  {P : Problem K d p} {s : Seed} {bank : Bank}

def gatherRows (l : Fin p → Fin p) (j : Fin p) :=
  let b := tabulate (Bound.given p) fun i => ⟨decide (l i = j),2+1+1+1⟩
  let t := compact b.value
  (⟨t.value,1+b.cost+1+t.cost⟩ : Result (Selection p))

def gatherAxes (S : Fin p → Flags d) (l : Fin p → Fin p) (j : Fin p) :=
  let b := tabulate (Bound.given d) fun x => ⟨decide (l j = j) && S j x,2+1+1+1+5+1⟩
  let t := compact b.value
  (⟨t.value,1+b.cost+1+t.cost⟩ : Result (Selection d))

def rowPrice (l : Fin p → Fin p) (j : Fin p) := 1+loopCost p 5+1+(compact (bucket l j)).cost
def axisPrice (S : Fin p → Flags d) (l : Fin p → Fin p) (j : Fin p) :=
  1+loopCost d 11+1+(compact (active S l j)).cost

theorem gatherRows_eq (l : Fin p → Fin p) (j : Fin p) :
    gatherRows l j = ⟨rows l j,rowPrice l j⟩ := by
  simp only [gatherRows,tabulate_uniform]; rfl

theorem gatherAxes_eq (S : Fin p → Flags d) (l : Fin p → Fin p) (j : Fin p) :
    gatherAxes S l j = ⟨axes S l j,axisPrice S l j⟩ := by
  simp only [gatherAxes,tabulate_uniform]; rfl

def gatherSlice (P : Problem K d p) (h : Fin r → Fin p) : Result (Problem K d r) :=
  let t := tabulate (Bound.given r) fun i => tabulate (Bound.given d) fun j =>
    ⟨P.sets (h i) j,1+2+5⟩
  let z := tabulate (Bound.given r) fun i => tabulate (Bound.given d) fun j =>
    ⟨P.rows (h i) j,1+2+5⟩
  ⟨⟨P.matrix,t.value,of z.value⟩,1+t.cost+1+z.cost+1+3⟩

def gatherPrice (d r : ℕ) := 1+rowsCost r d 8+1+rowsCost r d 8+1+3

omit [Field K] in
theorem gatherSlice_eq (P : Problem K d p) (h : Fin r → Fin p) :
    gatherSlice P h = ⟨P.slice h,gatherPrice d r⟩ := by
  simp only [gatherSlice,tabulate_uniform]; rfl

structure Block (K : Type) (d p : ℕ) where
  selection : Selection p
  result : Rect K selection.size d

def Block.Good (x : Block K d p) (P : Problem K d p) (l : Fin p → Fin p) (j : Fin p) :=
  x.selection = rows l j ∧ (P.slice x.selection.index).Gives x.result

variable [DecidableEq K]

def one (s : Seed) (bank : Bank) (P : Problem K d p) (l : Fin p → Fin p)
    (j : Fin p) : Result (Block K d p) :=
  let u := gatherRows l j
  let v := gatherAxes P.sets l j
  let t := gatherSlice P u.value.index
  let z := chain s bank t.value v.value.index
  ⟨⟨u.value,z.value⟩,1+u.cost+2+v.cost+2+t.cost+2+2+z.cost⟩

def setup (S : Fin p → Flags d) (l : Fin p → Fin p) (j : Fin p) :=
  1+rowPrice l j+2+axisPrice S l j+2+gatherPrice d (rows l j).size+2+2

theorem one_eq (s : Seed) (bank : Bank) (P : Problem K d p) (l : Fin p → Fin p)
    (j : Fin p) :
    let z := chain s bank (P.slice (rows l j).index) (axes P.sets l j).index
    one s bank P l j = ⟨⟨rows l j,z.value⟩,setup P.sets l j+z.cost⟩ := by
  unfold one
  rw [gatherRows_eq,gatherAxes_eq]
  simp only [gatherSlice_eq,setup]

end
end FastLDMI.Odd.Group
