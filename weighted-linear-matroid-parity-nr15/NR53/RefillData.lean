import NR53.ShrinkRun
import NR53.ShrinkRead
import NR53.LeafOrder

/-! Scan positive records in postorder for one retained axis. Each frame stores the previous head and the handle of the computed contact block. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Refill
open Matrix Finset Skew Wedge Front Phys
variable {F : Type} [Field F] [DecidableEq F] {n d o m a b : ℕ}

section

abbrev File (F : Type) := Shrink.Bundle F × Mem ℕ
abbrev Cell (F : Type) := ℕ × ℤ × Pile F

namespace File
variable (x : File F)
abbrev rows := x.1.1.1
abbrev table := x.1.1.2.1
abbrev width := x.table.1.1
abbrev tape := x.1.1.2.2
abbrev count := x.tape.1
abbrev flags := x.tape.2.1.2
abbrev vectors := x.tape.2.2
abbrev blocks := x.1.2
abbrev root := x.2

def data (o : ℕ) : Data F :=
  ((x.width,x.rows),fun _ => 0,x.blocks o,fun _ => 0)

def seed (i : ℕ) : Cell F := (x.root i,x.table.2 i,blankPile F)

def write (i o : ℕ) (v : Cell F) : Cell F :=
  let z := x.flags o
  let j := z.1
  let l := z.2.2.2.1
  let same := decide (i = j)
  let y := x.vectors o i - if same then 1 else 0
  if z.2.2.2.2 i then
    (j,(if same then v.2.1+l else v.2.1-l),Pile.add v.2.2 l.toNat v.1 y (x.data o) i)
  else v

def cell (i : ℕ) := scan (x.seed i) (x.write i)
def pile (n o : ℕ) (i : Fin n) := (x.cell i.val o).2.2
def price (n o : ℕ) (i : Fin n) := (x.cell i.val o).2.1
def pin (n o : ℕ) (i : Fin n) :=
  if h : (x.cell i.val o).1 < n then (⟨(x.cell i.val o).1,h⟩ : Fin n) else i

def line := tab ((0,0,blankPile F) : Cell F) x.width (fun i => x.cell i x.count)
def heads := tab 0 x.width (fun i => (x.line i).1)
def fees := tab (0:ℤ) x.width (fun i => (x.line i).2.1)
def towers := tab (blankPile F) x.width (fun i => (x.line i).2.2)

end File

end

/-! Exact contents of a frame written by the per-axis scan, including the signed offset in either characteristic. -/
section
variable {x : File F} {r : Bool} {i j k : Fin n} {L J : Set (Fin n)}
  {p s π q t u : Fin n → ℤ} {l : ℤ} {v : Fin n → F}
  {root f g : Fin n → Fin n} {r₀ : Mem ℕ} {h h' : Fin n → Pile F}
  {C : Matrix (Fin n) (Fin n) F} {A H : Form F (Fin n → F)}
  {P₀ P₁ Q₀ Q₁ : FamilyOut F (Fin n)}
  {A₀ A₁ B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α β : Spin.Structure (Fin n)}
local notation "V" => Fin n → F
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)

abbrev tag (x : File F) (n : ℕ) := orderTag n x.tape
abbrev Orders (x : File F) (r : Bool) (o : ℕ) (α : Spin.Structure (Fin n)) :=
  Spin.Routed (tag x n) (StoredAt n x.rows x.blocks) r o α

def Selected (x : File F) (n o : ℕ) (i : Fin n) := (tag x n).zone o i

theorem skipped (u : ¬Selected x n o i) : x.cell i.val (o+1) = x.cell i.val o := by
  change (x.flags o).2.2.2.2 i.val ≠ true at u
  change x.write _ _ _ = _
  simp only [File.write,u,Bool.false_eq_true,↓reduceIte,File.cell]

theorem update (e : (tag x n).Known o L π p s l j v A₀) (u : i ∈ L) :
    x.cell i.val (o+1) = (j.val,stretch (x.price n o) j l i,
      Pile.add (x.pile n o i) l.toNat (x.cell i.val o).1 (offset j v i) (x.data o) i.val) := by
  have w : (x.flags o).2.2.2.2 i.val = true := (e.area i).mpr u
  have t : (x.flags o).2.2.2.1 = l := e.time
  have q : (x.flags o).1 = j.val := e.pin
  have k : x.vectors o i.val = v i :=
    (rectangle_in x.vectors e.valid i.isLt).symm.trans (congrFun e.row i)
  change x.write _ _ _ = _
  simp only [File.write,w,↓reduceIte,t,q,k,decide_eq_true_eq,File.pile,File.cell]
  by_cases a : i = j
  · subst i
    simp [stretch,offset,axis,File.price,File.cell]
  have g : i.val ≠ j.val := fun h => a (Fin.ext h)
  simp [stretch,offset,axis,Ne.symm a,g,File.price,File.cell]

end

end NR53.Branched.Refill
