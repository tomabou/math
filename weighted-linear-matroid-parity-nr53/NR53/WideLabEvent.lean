import NR53.ArchiveDense

/-! A sparse transcript for one positive interval. Repeated mentions are harmless. At a cold-to-hot transition the two scalars give the length and height just before the transition. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Archive.Wide
open Finset Phys.Uncut
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
variable {i j k l n t σ : ℕ} {G G₀ Z : Mem (Pile F)}

abbrev Touch (F : Type) := Bool × ℕ × ℕ × F × ℕ × ℕ
abbrev Event (F : Type) := (ℕ × Data F) × File (Touch F)

def dest (x : Cabinet F) (i : ℕ) := pinAt x.1.1.1.1 (contact x) i
def changeAt (x : Cabinet F) (i : ℕ) :=
  x.1.1.1.1.2.1 i ≠ dest x i ∨ factorAt (contact x) i ≠ 0

def Mention (e : Event F) (i : ℕ) :=
  ∃ k < e.2.1, (e.2.2 k).1 = true ∧ (e.2.2 k).2.1 = i

def Matches (x : Cabinet F) (n : ℕ) (prev : Mem Bool) (q : Touch F) :=
  let i := q.2.1
  i < n ∧ flags x i = true ∧ q.2.2.1 = dest x i ∧
    q.2.2.2.1 = factorAt (contact x) i ∧
    (prev i = false → q.2.2.2.2 = ((x.2 i).1,(x.2 i).2.1))

structure Shows (x : Cabinet F) (n : ℕ) (prev : Mem Bool) (e : Event F) : Prop where
  duration : e.1.1 = elapsed x
  packet : e.1.2 = now x
  listed : ∀ k < e.2.1, (e.2.2 k).1 = true → Matches x n prev (e.2.2 k)
  cover : ∀ i < n, flags x i = true → (prev i = false ∨ changeAt x i) → Mention e i

def costOf (e : Event F) := e.2.1 + 1
def recordCost (a : Mem (Event F)) (m : ℕ) := ∑ j ∈ range m, costOf (a j)

end NR53.Front.Archive.Wide
