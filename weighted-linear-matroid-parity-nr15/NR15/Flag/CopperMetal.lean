import NR15.Flag.TorchHear
import NR15.Flag.DeckFinish
import NR15.Flag.PairCost
/-! Masked contacts of the heavy cell. A key can be a numeric
alias of an incoming real axis or an active arm register. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Copper
open NR53 NR53.Front NR53.Phys NR53.Phys.Bands Finset Module
open NR15.Run NR15.Tier NR15.Flag.Numerical
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {N : ℕ} {c : Bool}
    {i j k l n m o p t r h : ℕ} {δ : ℝ}
    {ι : Type} {T : ι → ℝ}

open NR15.Flag.Ordered NR15.Root.DNS

abbrev Bar (F : Type) := (PairGrid.Desk × Mem ℤ × Mem ℕ) × Grid F × Mem F × ℤ
abbrev Cast (F : Type) := Bar F × PairGrid.Group

def desk (v : Bar F) := v.1.1
def list (v : Bar F) := (desk v).1.1
def owner (v : Bar F) := (desk v).2.1
def price (v : Bar F) := v.1.2.1
def slot (v : Bar F) := v.1.2.2

def value (v : Bar F) (i j : ℕ) :=
  if owner v j = owner v i then 0 else if price v j + price v i = 0 then
    -v.2.1 (slot v i) (slot v j) else 0
def rawAt (v : Bar F) (i : ℕ) := v.2.2.1 (slot v i)
def trialAt (v : Bar F) (i : ℕ) :=
  if v.2.2.2 = price v i then rawAt v i else 0

def project (v : Bar F) := Torch.emit (list v) id id (fun _ => 0)
def raw (v : Bar F) := Torch.emit (list v) id (rawAt v) (fun _ => 0)
def trial (v : Bar F) := Torch.emit (list v) id (trialAt v) (fun _ => 0)
def cast (v : Bar F) : Cast F := (v,PairGrid.group (desk v))
def dark (v : Cast F) := Tile.paste v.2.2.2 v.2.1.1 (value v.1) (fun _ _ => 0)
def pale (v : Cast F) := Tile.paste v.2.2.1 v.2.1.2 (value v.1) (fun _ _ => 0)
def rows (v : Bar F) : PairGrid.Readings F :=
  (project v,dark (cast v),pale (cast v))

variable {v : Bar F} {S : Finset ℕ} {Y : Type}
theorem inspect {g u : Mem Y} (h : i ∈ Tile.names (list v)) :
    Torch.emit (list v) id g u i = g i := by
  obtain ⟨k,t,rfl⟩ := mem_image.mp h
  exact scatter_on (dest:=(list v).2) (f:=g ∘ (list v).2)
    (mem_range.mp t) (fun _ _ l => congrArg g l.symm)

theorem trial_get (h : i ∈ Tile.names (list v)) : trial v i = trialAt v i := inspect h
theorem raw_get (h : i ∈ Tile.names (list v)) : raw v i = rawAt v i := inspect h

theorem get (e : i ∈ Tile.names (list v)) (y : j ∈ Tile.names (list v))
    (h : PairGrid.light (desk v) i = true)
    (g : (desk v).1.2 i = true ∨ (desk v).1.2 j = true) :
    (if (desk v).1.2 i then (rows v).2.1 ((rows v).1 i) j
    else (rows v).2.2 ((rows v).1 i) j) = value v i j := by
  have m : project v i = i := inspect e
  change i ∈ Tile.names (desk v).1.1 at e
  change j ∈ Tile.names (desk v).1.1 at y
  simp only [Tile.names] at e y
  rw [rows]
  split <;> simp_all [m,dark,pale,cast,Tile.value,Tile.names,PairGrid.group,PairGrid.part,
    Stack.contents,PairGrid.darkSide]

end NR15.Flag.Aux.Copper
