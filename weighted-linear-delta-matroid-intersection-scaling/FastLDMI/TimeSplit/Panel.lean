import FastLDMI.TimeSplit.Chunk

/-!
# Computing one panel of a supported product
-/

namespace FastLDMI.TimeSplit

open MM MM.Schur Matrix
open scoped Matrix
noncomputable section

variable {K : Type} [Field K] {n p m b : ℕ} {d : Bank}
variable {k s : ℕ}

/-- Read a column chunk of X with clipping. Compute base and offset,
compare against the inner width, branch, and fetch the references and
selected scalar. -/
def cutCols (s : ℕ) (X : Rect K n k) (a : ℕ) : Result (Mat K n s) :=
  tabulate (Bound.given n) fun i =>
    tabulate (Bound.given s) fun j =>
      ⟨if h : s*a+j.val < k then X i ⟨s*a+j.val,h⟩ else 0,1+1+1+1+1+1+1+1+1+1⟩

def cutColsTime (n s : ℕ) := loopCost n (loopCost s 10)

theorem cutCols_eq (s : ℕ) (X : Rect K n k) (a : ℕ) :
    cutCols s X a = ⟨chunk X a,cutColsTime n s⟩ := by
  simp only [cutCols,tabulate_uniform]
  rfl

def partials (d : Bank) (X : Rect K n k) (Y : Rect K k s) :=
  tabulate (Bound.given (blocks k s)) fun a =>
    let u := cutCols s X a.val
    let v := cut s Y a.val
    let z := run d (Matrix.of u.value) (Matrix.of v.value)
    ⟨z.value,1+u.cost+1+v.cost+1+z.cost⟩

def partialCost (d : Bank) (K : Type) [Field K] (n s : ℕ) :=
  1 + cutColsTime n s + 1 + cutTime s s + 1 + time d K n s s

theorem partials_eq (g : d.Good) (X : Rect K n k) (Y : Rect K k s) :
    partials d X Y = ⟨fun a => chunk (s:=s) X a.val * slice (b:=s) Y a.val,
      loopCost (blocks k s) (partialCost d K n s)⟩ := by
  simp only [partials,cutCols_eq,cut_eq,run_eq g,tabulate_uniform]
  rfl

/-- One cell of the sum reads three levels and their scalar indices. -/
def collapse {k : ℕ} (Z : Fin k → Mat K n s) :=
  tabulate (Bound.given n) fun i =>
    tabulate (Bound.given s) fun j =>
      addUp (Bound.given k) fun a => ⟨Z a i j,1+1+1+1+1+1⟩

def panel (d : Bank) (X : Rect K n k) (Y : Rect K k s) : Result (Mat K n s) :=
  let a := partials d X Y
  let z := collapse a.value
  ⟨z.value,1+1+1+1+1+a.cost+1+z.cost⟩

def panelCost (d : Bank) (K : Type) [Field K] (n k s : ℕ) :=
  5 + loopCost (blocks k s) (partialCost d K n s) + 1 +
    loopCost n (loopCost s (loopCost (blocks k s) 6))

theorem panel_eq (g : d.Good) (h : 0 < s) (X : Rect K n k) (Y : Rect K k s) :
    panel d X Y = ⟨X*Y,panelCost d K n k s⟩ := by
  simp only [panel,partials_eq g,collapse,addUp_uniform,tabulate_uniform]
  congr 1
  ext i j
  rw [total_eq,chunk_product h]

end
end FastLDMI.TimeSplit
