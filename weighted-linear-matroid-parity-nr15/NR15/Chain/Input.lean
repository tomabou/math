import NR15.Bank.Entry
import NR15.Bisect.Code
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Chain

open NR53 Front Wedge Phys Repair NR15.Bank NR15.Ridge NR15.Handoff
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n b H N h J i k l m o t d R Q : ℕ}
 {a a₀ a₁ a₂ : Old F n} {b₀ b₁ b₂ : New F n} {z z' : Cabinet F}
 {p : Mouth.Scale} {S E U : Set (Fin n)} {χ : Fin n → Bool}
 {f : Mem Bool} {v w A V : Grid F} {m₀ m₁ m₂ : Mem ℕ}
 {G G₁ G₂ : Matrix (Fin n) (Fin n) F}
 {X : Type} {goal : Actual.Middle.Target F X n} {r : Actual.Middle.Layer F n}
 {ι : Type*} {T : ι → ℝ} {δ c₀ c₁ c₂ : ℝ} {book : Mem Page}
 {L L₁ L₂ L₃ : List (Stroke F n)}
 {κ : Spin.Archive F (Fin n)} {X₀ : List (Fin n)} {c : Deck F n} {σ : Fin n → ℤ}


abbrev Zone := (Mouth.Scale × ℕ) × Mem Page
abbrev Box := Zone × (ℕ × ℕ) × ℕ
abbrev Task (F : Type) := Box × Cabinet F × Grid F × Grid F
abbrev Answer (F : Type) := Dawn.Landing F × ℕ

def task (p : Mouth.Scale) (H : ℕ) (book : Mem Page) (i k o : ℕ)
    (z : Cabinet F) (v A : Grid F) : Task F := ((((p,H),book),(i,k),o),z,v,A)

def ans (z : Cabinet F) (m : Mem ℕ) (t : ℕ) : Answer F := ((z,m),t)

def size (x : Task F) := x.1.2.1.2
def split (x : Task F) := size x / 2
def start (x : Task F) := x.1.2.1.1
def mask (x : Task F) (k : ℕ) := (x.1.1.2 k).1
def dark (x : Task F) := (Repair.printed x.2.1).1.2
def axes (x : Task F) := (Repair.printed x.2.1).1.1
def test (x : Task F) := decide (size x = 1)

def bottom (x : Task F) : Task F :=
  ((x.1.1,(start x + split x,size x - split x),x.1.2.2 + split x),x.2)

def unit (x : Task F) : Bank.Input F :=
  ((x.1.1.2 (start x),x.2.1),x.2.2.1,x.2.2.2,x.1.2.2)

def Leaf : Run.Row (Task F) (Answer F) := fun x y t =>
  RunOne (unit x) y.1 t ∧ y.2 = (x.1.1.2 (start x)).2.1

def merge (x : Task F) (y z : Answer F) : Answer F :=
  ans z.1.1 (Journal.meet (axes x) y.1.2 z.1.2) (y.2+z.2)

def Join : Run.Row ((Task F × Answer F) × Answer F) (Answer F) := fun w y t =>
  y = merge w.1.1 w.1.2 w.2 ∧ (axes w.1.1:ℝ) ≤ t ∧ 1 ≤ t


end NR15.Chain
