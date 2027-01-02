import NR15.Span.Count
import NR15.Span.Quota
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

/-- The common length certificate is needed only from a marked pair to a different pair. -/
structure Distance (x : Meter.Source F n) (k : ℕ) (a : Old F n) (b : New F n) : Prop where
  more : ∀ m ∈ x.hit, ∀ j, x.root m ≠ x.root j →
    share m (deck n b.state) j ≤ share m (Meter.system a) j + k*count x (Slope.cell a m)
  less : ∀ m ∈ x.hit, ∀ j, x.root m ≠ x.root j →
    share m (Meter.system a) j ≤ share m (deck n b.state) j + k*count x (Slope.cell a m)

def Cover (x : Meter.Source F n) (Z : List (Fin n)) :=
  ∀ m ∈ x.hit, ∀ j, x.root m = x.root j → j ∈ Z

theorem loss_le (q : Ascent.Round x g₀ s u₁ u₀ i t b₀ b₁ L u)
    (y : Distance x k u₀ b₀) (h : Distance x k u₁ b₁)
    (g : m ∈ x.hit) (v : m ∈ Slope.cell u₁ i) (w : minor u₀ u₁ b₀ b₁ m L)
    (a : Cover x Z) (j : Fin n) :
    debt Z m L j ≤ 2 * (k * count x (Slope.cell u₁ i)) * flag (Slope.cell u₁ i) j := by
  obtain ⟨_,_,_,_,_,r,_,p⟩ := q.data
  unfold debt
  split
  · exact Nat.zero_le _
  next nd =>
    by_cases e : j ∈ Slope.cell u₁ i
    · rw [Balance.flag,ite_eq_left e,mul_one]
      have l : x.root m ≠ x.root j := fun a₀ => nd (a m g j a₀)
      have l₁ := y.more m g j l
      have l₂ := h.less m g j l
      have d : Slope.cell u₀ m ⊆ Slope.cell u₁ m := fun _ t => r.order t
      have z := Nat.mul_le_mul_left k (count_mono x d)
      rw [cell_same v] at z l₂
      have := w j
      omega
    rw [quiet_loss p.effect.story.axis.trail (p.effect.idle _ e)]
    exact Nat.zero_le _


end NR15.Reach
