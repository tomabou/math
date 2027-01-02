import NR15.Ascent.Fill
import NR15.Ascent.Action
import NR15.Ascent.Relation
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

def rate (δ : ℝ) (p : Mouth.Scale) (H N h J : ℕ) (κ : Spin.Archive F (Fin n))
    (Z : List (Fin n)) (b₀ b₁ : New F n) (c : Deck F n) (σ : Fin n → ℤ)
    (L L₃ : List (Stroke F n)) (k t u w : ℕ) (z : List (Fin n) → ℕ) :=
  Chain.amount δ N H u (ledger p N h J κ Z b₀ b₁ c σ L L₃ k t w (z Z))

theorem Rise.walk (v : Rise x g A d a a₀ k t b₀ b₁ L u w z)
    (y : 0 ≤ δ) (f : Ascent.Shape x g N h J)
    (e : Volume.End κ (deck n b₁.state) c L₃ g.color (leafPrice n b₁.state) σ)
    (Z : List (Fin n)) (r : Chain.Filled g.rows x.cap a₀ b₀ D₀) :
    ∃ D₁, Chain.Filled g.rows x.cap a b₁ D₁ ∧
      Walk (update δ) ((A,d+k),D₀) ((A,d),D₁)
        (rate δ x.scale x.cap N h J κ Z b₀ b₁ c σ L L₃ k t u w z) k := by
  induction v generalizing L₃ with
  | nil =>
    refine ⟨_,r,?_⟩
    rw [rate,ledger_nil,amount_zero]
    exact .nil _
  | @cons d k t b j u w a a₁ a₀ i b₀ b₁ b₂ L₁ L₂ z v q ih =>
    obtain ⟨D₁,m₁,l⟩ := ih (Rise.prior q e) r
    obtain ⟨D₂,m₂,h₂⟩ := q.filled y f e Z m₁
    have g₀ := l.trans (Walk.one (one h₂))
    unfold rate at g₀
    rw [sum_amount,ledger_add x.scale h (v.history q.course.trail.left)
      q.course.trail e.course.trail] at g₀
    rw [show d+(k+1) = d+1+k by omega]
    exact ⟨_,m₂,g₀⟩


end NR15.Ascent
