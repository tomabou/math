import NR15.Span.Line

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Reach

open NR53 NR53.Front NR53.Phys NR53.Repair NR53.Wedge NR53.Skew NR53.Skew.Hubs
open NR15.Ridge NR15.Mouth NR15.Descent NR15.Handoff Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n b d h k l H N R t u : ℕ}
  {p : Scale} {S E C U V : Set (Fin n)} {i j m : Fin n}
  {a a₀ a₁ a₂ : Deck F n} {f : Mem Bool} {z z' : Cabinet F}
  {g g' : Fin n → Fin n} {χ : Fin n → Bool} {L L₁ L₂ : List (Stroke F n)}
  {Y : Type} {q : Fin n → Y} {G D : Matrix (Fin n) (Fin n) F}
  {X₀ K : Type} [Fintype X₀] [Fintype K] {B : Family F (Fin n) X₀} {A : Hubs B K}
  {P : K → FamilyOut F (Fin n)} {w : Look A z P} {e : Stroke F n}
  {π σ : Fin n → ℤ}
variable {δ μ : Fin n → ℕ} {φ : Set (Fin n) → ℕ}
variable {zs : List (Cabinet F)} {v : Grid F} {G₀ G₁ G₂ : Matrix (Fin n) (Fin n) F}
open NR15.Bank
variable {X : Type} {g₀ : Actual.Middle.Target F X n} {r : Actual.Middle.Layer F n}
  {pg : Bank.Page} {o : ℕ} {b₀ b₁ b₂ : Bank.New F n} {m₀ : Mem ℕ}
  {u₀ u₁ u₂ : Bank.Old F n} {v' : Grid F} {J : Matrix (Fin n) (Fin n) F}
  {M O : (Fin n → F) →ₗ[F] (Fin n → F)}
variable {x : Meter.Source F n} {book : Mem Bank.Page} {k₁ k₂ t₁ t₂ d₁ d₂ j₀ j₁ j₂ j₃ : ℕ}
  {g₁ : Mem ℕ} {E₁ E₂ S₁ S₂ : Set (Fin n)}
variable {s : Chain.Strip} {strips : Mem Chain.Strip} {miss : List (Fin n) → ℕ}
  {fee : ℕ}
open NR15.Balance
variable {Z : List (Fin n)}

theorem gap_list (h : Marked C f) (l : Crown.Relates q f zs L)
    (x : Trail a a₁ L) (m j : Fin n) :
    share m a₁ j + loss m L j ≤ share m a j + elapsedAll zs * flag C j := by
  induction l generalizing a a₁ with
  | nil =>
    cases x
    simp [elapsedAll,loss]
  | @cons _ _ _ _ _ _ _ y ys L w r _ ih =>
    cases x with
    | cons e v =>
      have t := gap_le w r e h m j
      have u := ih v
      rw [show loss m (stroke w::L) j = gap m (stroke w) j + loss m L j from rfl,
        show elapsedAll (y::ys) = elapsed y + elapsedAll ys from rfl,Nat.add_mul]
      omega

def minor (u₀ u₁ : Bank.Old F n) (b₀ b₁ : New F n)
    (m : Fin n) (L : List (Stroke F n)) :=
  ∀ j, share m (deck n b₁.state) j + loss m L j + share m (Meter.system u₀) j ≤
   share m (deck n b₀.state) j + share m (Meter.system u₁) j

theorem minor.join (a : minor u₀ u₁ b₀ b₁ m L₁)
    (b : minor u₁ u₂ b₁ b₂ m L₂) :
    minor u₀ u₂ b₀ b₂ m (L₁++L₂) := by
  intro j
  have r : loss m (L₁++L₂) j = loss m L₁ j + loss m L₂ j := by simp [loss]
  rw [r]
  have := a j
  have := b j
  omega


end NR15.Reach
