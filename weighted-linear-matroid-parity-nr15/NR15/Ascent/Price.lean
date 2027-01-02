import NR15.Ascent.Travel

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

/-- The labels and the postorder archive are used only in the bound. -/
def envelope (p : Mouth.Scale) (N h J : ℕ) (L : List (Stroke F n)) (t w z Q : ℕ) :=
  4*(N*t) + Volume.fallen p L + w + J * (Volume.fallen p L + h*Q + h*z)

variable {α : Spin.Structure (Fin n)}

theorem ledger_bound (l : Height.Limited κ α Z (Q:ℤ)) (p : Mouth.Scale)
    (e : k ≤ t) :
    ledger p N h J κ Z b₀ b₁ c σ L [] k t w z₀ ≤
      envelope p N h J L t w z₀ Q := by
  have a := Volume.credit_bound p h l (deck n b₀.state) c σ L
  have f : gap p h κ Z b₀ b₁ c σ L [] ≤ Volume.fallen p L + h*Q := by
    rw [gap,List.append_nil]
    exact (Nat.sub_le ..).trans a
  refine Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_right ?_ _) _)
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right f _))
  rw [Nat.mul_add]
  have := Nat.mul_le_mul_left N e
  omega

theorem Rise.total (v : Rise x g A 0 a a₀ k t b₀ b₁ L u w z)
    (y : 0 ≤ δ) (f : Ascent.Shape x g N h J)
    (e : Volume.End κ (deck n b₁.state) c [] g.color (leafPrice n b₁.state) σ)
    (l : Height.Limited κ α Z (Q:ℤ)) (r : Chain.Filled g.rows x.cap a₀ b₀ D₀) :
    ∃ D₁, Chain.Filled g.rows x.cap a b₁ D₁ ∧
      rebuild δ ((A,k),D₀) D₁
        (Chain.amount δ N x.cap u (envelope x.scale N h J L t w (z Z) Q) + 1) := by
  obtain ⟨D₁,m₁,h₁⟩ := v.walk y f e Z r
  rw [Nat.zero_add] at h₁
  refine ⟨_,m₁,_,_,h₁,le_refl k,rfl,?_⟩
  exact add_le_add (le_amount δ y f.frame.height (ledger_bound l x.scale v.route.spent.1)) le_rfl


end NR15.Ascent
