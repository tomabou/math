import NR15.Control.Drive
import NR15.Root.HighMotion
import NR15.Root.Output
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Control


open NR53 Finset
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {S X Y Z : Type} 
  {g h i j m n k d : ℕ} {μ δ σ : ℝ}
open NR15.Digit
open scoped symmDiff
variable {t : Stage F} {s s' : S} {p : I → S} {u : I → Stage F}

/-- Snapshot commitments at a fixed price. A state may retain auxiliary
tables between calls. The number of successful comparisons is observable. -/
structure Machine (F S X : Type) [Field F] [DecidableEq F] where
  code : Stage F → S → X
  read : (t : Stage F) → S → t.Snapshot
  ok : Stage F → S → Prop
  limit : Stage F → ℕ
  ask : Stage F → S → ℕ → ℕ × S
  bill : Stage F → S → ℕ → ℝ
  basis : ∀ t s, ok t s →
    let z := read t s
    Feasible t.array.matrix (markedCost t.charge z.chosen) z.dual z.chosen z.live
  move : ∀ t s g, ok t s → 0 < g → g ≤ t.rows →
    let y := ask t s g
    let a := read t s
    let b := read t y.2
    ok t y.2 ∧ b.dual = a.dual ∧
    Root.Capped t.array.matrix (markedCost t.charge a.chosen) a.dual a.chosen a.live
      b.chosen b.live g y.1
  one : ∀ t s g, ok t s → 0 < g → g ≤ t.rows → 1 ≤ bill t s g
  paid : ∀ {J : Type} (v : J → Stage F) (p : J → S) (g : J → ℕ),
    (∀ i, ok (v i) (p i)) → (∀ i, 0 < g i) → (∀ i, g i ≤ (v i).rows) →
    Paced F (fun i => (code (v i) (p i),g i))
      (fun i => let y := ask (v i) (p i) (g i); (y.1,code (v i) y.2))
      (fun i => bill (v i) (p i) (g i)) (fun i => limit (v i))

namespace Machine

abbrev Loc (F S : Type) [Field F] [DecidableEq F] := Stage F × S × ℕ
abbrev Arg (X : Type) := ℕ × X × ℕ
variable (a : Machine F S X)

def valid (x : Loc F S) := a.ok x.1 x.2.1 ∧ x.2.2 ≤ x.1.rows
def display (x : Loc F S) : Arg X := (x.1.rows,a.code x.1 x.2.1,x.2.2)
def increment (r g j : ℕ) := if j < g ∨ r ≤ 2*g then 0 else 2*g
def advance (x : Loc F S) : Loc F S :=
  if x.2.2 = 0 then x else
    let y := a.ask x.1 x.2.1 x.2.2
    (x.1,y.2,increment x.1.rows x.2.2 y.1)
def expense (x : Loc F S) :=
  if x.2.2 = 0 then (1:ℝ) else a.bill x.1 x.2.1 x.2.2

theorem stay {x : Loc F S} (b : a.valid x) : a.valid (a.advance x) := by
  unfold advance
  split
  · exact b
  next v =>
    refine ⟨(a.move x.1 x.2.1 x.2.2 b.1 (Nat.pos_of_ne_zero v) b.2).1,?_⟩
    dsimp only [increment];split <;> omega

theorem one_expense {x : Loc F S} (b : a.valid x) : 1 ≤ a.expense x := by
  unfold expense;split
  · exact le_rfl
  next v => exact a.one _ _ _ b.1 (Nat.pos_of_ne_zero v) b.2

end Machine


end NR15.Control
