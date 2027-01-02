import NR15.Bluff.Scan
import NR15.Bluff.Cost
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Bluff


open NR53 NR53.Phys NR53.Phys.Bands NR53.Front Finset NR15.Run NR15.Ledge
open NR53.Phys.Bands.Level (boundary depth)
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n m d l j r t b : ℕ}
  {x : Cabinet F} {i z : Fin n} {Z : Set (Fin n)} {s : Ids} {f : Mem Bool}
  {I : Type*} {X Y : Type} {a : I → X} {T U V : I → ℝ} {p : I → Cabinet F}
  {h : I → Ids} {c k e : I → ℕ} {o : I → Mem ℕ}
set_option maxHeartbeats 700000

/-- New width, old-to-new address, charge by new coordinate, and retained height. -/
abbrev Line := ℕ × Mem ℕ × Mem ℕ × Mem ℕ
def choose (y : Line) (j : ℕ) := if y.2.1 j < y.1 then y.2.1 j else 0
def left (y : Line) (j : ℕ) := y.2.2.1 (choose y j)
def right (y : Line) (j : ℕ) := y.2.2.2 (choose y j)

abbrev Book (F : Type) := Cabinet F × Ids × Line
def line (a : Book F) (j : ℕ) :=
  let g := peak a.1 j a.2.1
  let b := base a.1 j g (Level.count a.1)
  max 4 (max (b + left a.2.2 j + 1) (depth a.1 j + 2 - right a.2.2 j))
def table (a : Book F) : NR15.Flag.Aux.Log := (a.2.2.2.1, tab 0 (Level.width a.1) (line a))

def pick (y : Line) (h₀ : 0 < y.1) (i : Fin n) : Fin y.1 :=
  ⟨choose y i.val,by unfold choose;split <;> assumption⟩

theorem table_eq (w : Level.Sound n x) (u : Lists f n s)
    (p₀ : ∀ z : Fin n, f z.val = true ↔ z ∈ Z) (y : Line) :
    (table (x,s,y)).2 i.val =
      cutoff x (Level.count x) Z (fun j => left y j.val) (fun j => right y j.val) i := by
  have hi := i.isLt.trans_eq w.dim.symm
  change tab 0 (Level.width x) (line (x,s,y)) i.val = _
  rw [tab_in _ _ hi]
  simp only [line,peak_eq u p₀,base_eq w.bound,cutoff]


end NR15.Bluff
