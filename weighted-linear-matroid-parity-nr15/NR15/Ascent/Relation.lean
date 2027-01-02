import NR15.Ascent.Ledger

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Ascent

open NR53 NR53.Front NR53.Phys NR53.Repair NR15.Slope NR15.Meter NR15.Run
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n H N k d t R i₀ j₀ l b : ℕ}
  {i j r : Fin n} {x : Source F n} {S E U V : Set (Fin n)}
  {a a₀ a₁ a₂ : Bank.Old F n} {y y₀ y₁ : Panel F} {m f : Mem Bool}
  {p : Mouth.Scale} {book book' : Mem Bank.Page}
  {ι : Type*} {T : ι → ℝ}
open NR15.Pursuit
variable {A : Mem Chain.Strip} {B : Mem Chain.Strip}

open NR53.Wedge NR15.Bank NR15.Ridge NR15.Descent NR15.Handoff
variable {X : Type} {g : Actual.Middle.Target F X n}
  {b₀ b₁ b₂ : Bank.New F n} {s : Chain.Strip} {m₀ m₁ m₂ : Mem ℕ}
  {G G₁ G₂ : Matrix (Fin n) (Fin n) F} {L L₁ L₂ L₃ : List (Stroke F n)}
  {o h J Q w u l₀ w₀ z₀ z₁ j₁ j₂ t₁ t₂ : ℕ} {δ c₀ c₁ c₂ : ℝ}
  {κ : Spin.Archive F (Fin n)} {Z : List (Fin n)} {c : Deck F n} {σ : Fin n → ℤ}
  {D D₀ D₁ D₂ : Chain.Desk F} {χ : Fin n → Bool}
variable {z z' : List (Fin n) → ℕ}

namespace Rise
variable (v : Rise x g A d a a₀ k t b₀ b₁ L u w z)
include v

theorem history (e : Aligned (deck n b₁.state)) :
    Trail (deck n b₀.state) (deck n b₁.state) L := by
  induction v with
  | nil => exact .nil e
  | cons _ q ih => exact (ih q.course.trail.left).chain q.course.trail

omit v in
theorem prior (q : Round x g s a₂ a i b b₁ b₂ L₂ j₁)
    (e : Volume.End κ (deck n b₂.state) c L₃ g.color (leafPrice n b₂.state) σ) :
    Volume.End κ (deck n b₁.state) c (L₂++L₃) g.color (leafPrice n b₁.state) σ :=
  ⟨q.course.chain e.course,e.final,e.table⟩
end Rise

theorem ledger_nil (p : Mouth.Scale) (N h J : ℕ) (κ : Spin.Archive F (Fin n))
    (Z : List (Fin n)) (b : New F n) (c : Deck F n) (σ : Fin n → ℤ)
    (L : List (Stroke F n)) :
    ledger p N h J κ Z b b c σ [] L 0 0 0 0 = 0 := by
  simp [ledger,gap,Volume.fallen,Volume.events,Volume.weigh,Volume.number,losses]


end NR15.Ascent
