import GMP.Ownership.Access

/-!
# Ownership regressions

These examples check values, complete scalar logs, and names.
A separate derivation checks the layout of each wire. The input
arrays may hold identical values.
-/

namespace GMP.Execution.Ownership.Examples

open Bundle Layout ScalarTrace

variable {F : Type} [Field F] [DecidableEq F]

/-- Swap a nested buffer for a replacement and write into the buffer
which emerges from the operation. The outer table stays in the frame. -/
def changeFirst (F : Type) :
    Code F (ℕ × Array (Array ℕ) × Array ℕ) (Array (Array ℕ) × Array ℕ) :=
  .pipe (.exchange (.table (.scalar .index)))
    (.frame (.store .index .arg (.lit .index 0) (.lit .index 7)))

def nested : Bank :=
  ⟨.pair .empty (.pair (.header 0 (.pair (.header 1 .empty) .empty)) (.header 2 .empty)),3⟩

abbrev arrays (F : Type) : Layout F (Array (Array ℕ) × Array ℕ) :=
  .pair (.table (.table .index)) (.table .index)

theorem changed (F : Type) :
    Typed (changeFirst F) (.pair .index (arrays F)) (arrays F) := by
  refine .pipe (b := arrays F) (.exchange .table) ?_
  apply Typed.frame
  let a : Layout F (Array ℕ) := .table (plain .index)
  have i : ViewAt (.lit .index 0) a .index := by
    simpa only [plain] using (ViewAt.lit (a := a) (d := .index) (y := 0))
  have h := Typed.store (a := a) (d := .index) (p := .arg) (v := .lit .index 7)
    .arg i .lit
  simpa only [a,plain] using h

example (a b : Array ℕ) :
    run (changeFirst F) (0,#[a],b) nested =
      ⟨((#[b],a.setIfInBounds 0 7),[.load,.compare,.guard,.load,.store,.assign,.store]),
        ⟨.pair (.header 0 (.pair (.header 2 .empty) .empty)) (.header 1 .empty),3⟩⟩ := rfl

example (a b : Array ℕ) :
    run (changeFirst F) (1,#[a],b) nested =
      ⟨((#[a],b.setIfInBounds 0 7),[.load,.compare,.guard,.assign,.store]),
        ⟨.pair (.header 0 (.pair (.header 1 .empty) .empty)) (.header 2 .empty),3⟩⟩ := rfl

/-- Both halves of the read-only view refer to the original array.
Only its length enters the allocation subroutine. -/
def zerosAlongside (F : Type) : Code F (Array ℕ) (Array ℕ × Array ℕ) :=
  .bind (.input (.pair .arg .arg) (.size (.fst .arg)))
    (.invoke .index (.snd .arg) (.alloc .index .arg (.lit .index 0))
      (.value (.split .fst .arg)))

theorem created (F : Type) :
    Typed (zerosAlongside F) (.table .index) (.pair (.table .index) (.table .index)) := by
  refine .bind (.input (b := .pair (.table .index) (.table .index))
    (.pair .arg .arg) (.size (b := .index) (.fst .arg))) ?_
  refine .invoke (b := .table .index) ?_ ?_ (.value (.split .fst .arg))
  · simp only [resultFormat,plain]
    exact .snd .arg
  have h := Typed.alloc (F := F) (a := .index) (d := .index) (n := .arg)
    (v := .lit .index 0) .arg .lit
  simpa only [plain] using h

example :
    run (zerosAlongside F) #[0,0] ⟨.header 0 .empty,1⟩ =
      ⟨((#[0,0],#[0,0]),[.load,.assign,.guard,.store,.arithmetic,
        .guard,.store,.arithmetic,.guard,.assign]),
        ⟨.pair (.header 0 .empty) (.header 1 .empty),2⟩⟩ := rfl

theorem nested_unique : nested.Unique := by
  intro i
  have c : i = 0 ∨ i = 1 ∨ i = 2 ∨ 3 ≤ i := by omega
  rcases c with rfl|rfl|rfl|h
  · decide
  · decide
  · decide
  have h₀ : 0 ≠ i := by omega
  have h₁ : 1 ≠ i := by omega
  have h₂ : 2 ≠ i := by omega
  simp [count,nested,issued,h₀,h₁,h₂]

theorem nested_input (F : Type) (i : ℕ) (a b : Array ℕ) :
    Fits (.pair .index (arrays F)) (i,#[a],b) nested.owners := by
  have cells (j : ℕ) (u : Array ℕ) :
      Fits (.table .index : Layout F _) u (.header j .empty) := by
    refine ⟨_,_,rfl,fun k _ => ?_,fun k _ => row_empty k⟩
    rw [row_empty]
    exact blank_empty
  have outer : Fits (.table (.table .index) : Layout F _) #[a]
      (.header 0 (.pair (.header 1 .empty) .empty)) := by
    refine ⟨_,_,rfl,fun j hj => ?_,fun j hj => ?_⟩
    · have e : j = 0 := by simpa using hj
      subst j
      exact cells _ _
    cases j with
    | zero => simp at hj
    | succ j => exact row_empty j
  have hi : Fits (Layout.index (F := F)) i .empty := blank_empty
  exact hi.pair (outer.pair (cells 2 b))

example (i : ℕ) (a b : Array ℕ) :
    let z := run (changeFirst F) (i,#[a],b) nested
    (changeFirst F).Executes (i,#[a],b) z.result ∧
      (arrays F).Fits z.result.1 z.bank.owners ∧ z.bank.Unique := by
  obtain ⟨e,ok,h,_⟩ := (changed F).preserved (nested_input F i a b) nested_unique
  exact ⟨e,ok,h⟩

end GMP.Execution.Ownership.Examples
