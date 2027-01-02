import NR15.Wake.Couple
import NR15.Ascent.Fill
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
variable {E₀ E₁ E₂ : Chain.Desk F}

theorem Round.tagged (q : Round x g s a a₀ i t b₀ b₁ L u) (y : 0 ≤ δ)
    (f : Ascent.Shape x g N h J)
    (e : Volume.End κ (deck n b₁.state) c L₃ g.color (leafPrice n b₁.state) σ)
    (Z : List (Fin n)) (r : Chain.Filled g.rows x.cap a₀ b₀ D₀)
    (t₀ : Flake.Same D₀ E₀) :
    ∃ D₁ E₁ key, Chain.Filled g.rows x.cap a b₁ D₁ ∧ Flake.Same D₁ E₁ ∧
    Journal.Stores (deck n b₁.state) L key ∧ Flake.Entry δ (s,E₀) (E₁,key)
      (Chain.amount δ N x.cap u
        (ledger x.scale N h J κ Z b₀ b₁ c σ L L₃ 1 t
          (low x.scale (cell a i) L) (missing x.scale (cell a i) Z L))) := by
  obtain ⟨_,_,_,_,_,v,j,w⟩ := q.data
  have fit := v.fit
  have l := v.positive.2
  obtain ⟨_,a₁,b⟩ := w.tagged y (f.stage q.large) e
    (by omega) (half x.scale (cell a i)) Z (by omega) r
  rw [Chain.time,ledger_one] at b
  rw [j]
  obtain ⟨_,u,e⟩ := t₀.entry b
  exact ⟨_,_,_,a₁,e,w.effect.story.stored,u⟩



end NR15.Ascent
