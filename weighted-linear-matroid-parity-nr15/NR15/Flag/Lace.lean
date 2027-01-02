import NR15.Flag.CrossPriced
import NR15.Flag.BeamBond
/-! Recover the constant side readings and the white fringe
entries from the lower physical endpoint and the frozen pins.
One sparse instruction is enough for each such value. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Lace
open NR53 NR15.Run NR15.Flag.Numerical Finset
open NR15.Flag.Aux.Pulse NR15.Flag.Aux.Sluice NR15.Flag.Aux.Crossing
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {i j k l n m o p t r h : ℕ} {δ : ℝ}
    {ι : Type} {T : ι → ℝ}
    {d : Mem (Event F)}


abbrev Item (F : Type) := (F × ℕ) × (F × ℕ) × F × ℕ
abbrev Recipe (F : Type) := Ids × Mem (Item F)
abbrev Source (F : Type) := Crossing.Packet F × Recipe F
abbrev Output (F : Type) := Grid F × Grid F
abbrev Page (F : Type) := Source F × Output F

def lower (v : Page F) := if Sluice.back v.1.1.1 then v.2.1 else old v.1.1.1
def eval (w : Item F) (A P : Mem F) := w.1.1*A w.1.2+w.2.1.1*A w.2.1.2+w.2.2.1*P w.2.2.2
def cell (v : Page F) (j i : ℕ) := eval (v.1.2.2 i) (lower v j) (v.2.2 j)
def setup (v : Page F) := Tile.paste (cols v.1.1.1) v.1.2.1 (cell v) v.2.2
def make (v : Page F) : Rotor.Job F :=
  (tape v.1.1,config v.1.1,Sluice.back v.1.1.1,setup v)
def page (x : Source F) : Page F := (x,runAll x.1.1)
def result (x : Source F) := Rotor.result (make (page x))

abbrev Pair (F : Type) := Page F × Grid F
def merged (v : Pair F) :=
  Tile.paste (cols v.1.1.1.1) (rows v.1.1.1.1) v.1.2.1 v.2
def reset (v : Page F) (G : Grid F) :=
  scatter (cols v.1.1.1).1 (cols v.1.1.1).2 (fun j => G ((cols v.1.1.1).2 j)) (old v.1.1.1)
def finalGrid (x : Source F) :=
  reset (page x) (merged (page x,result x))

variable {x : Source F} {v : Page F} {A : Grid F}

theorem setup_on (q : j ∈ Tile.names (cols v.1.1.1))
    (w : i ∈ Tile.names v.1.2.1) : setup v j i = cell v j i := by
  rw [setup,Tile.value,ite_eq_left ⟨q,w⟩]

theorem setup_off (w : i ∉ Tile.names v.1.2.1) : setup v j i = v.2.2 j i := by
  rw [setup,Tile.value,ite_eq_right (fun h => w h.2)]

theorem reset_at (q : j ∈ Tile.names (cols v.1.1.1)) : reset v A j = A j := by
  obtain ⟨k,p,rfl⟩ := mem_image.mp q
  exact scatter_on (mem_range.mp p) (fun _ _ h => congrArg A h.symm)

theorem untouched (q : j ∉ Tile.names (cols x.1.1)) : finalGrid x j = old x.1.1 j :=
  scatter_off fun _ h e => q (mem_image.mpr ⟨_,mem_range.mpr h,e.symm⟩)

theorem at_row (q : j ∈ Tile.names (cols x.1.1)) (v : i ∈ Tile.names (rows x.1.1)) :
    finalGrid x j i = (runAll x.1.1).1 j i := by
  rw [finalGrid,reset_at (v:=page x) q,merged,Tile.value]
  exact ite_eq_left ⟨q,v⟩

theorem at_arm (q : j ∈ Tile.names (cols x.1.1)) (v : i ∉ Tile.names (rows x.1.1)) :
    finalGrid x j i = result x j i := by
  rw [finalGrid,reset_at (v:=page x) q,merged,Tile.value]
  exact ite_eq_right (fun h => v h.2)

end NR15.Flag.Aux.Lace

