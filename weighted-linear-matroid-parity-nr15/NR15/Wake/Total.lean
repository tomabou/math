import NR15.Wake.Walk
import NR15.Ascent.Price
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

variable {α : Spin.Structure (Fin n)}

theorem room_spent {r t : ℝ} (e : r ≤ t) (m : ℝ) : r + m + 1 ≤ (t+1) + m := by linarith

theorem Rise.ordered (v : Rise x g A 0 a a₀ k t b₀ b₁ L u w z)
    (y : 0 ≤ δ) (f : Ascent.Shape x g N h J)
    (e : Volume.End κ (deck n b₁.state) c [] g.color (leafPrice n b₁.state) σ)
    (l : Height.Limited κ α Z (Q:ℤ)) (r : Chain.Filled g.rows x.cap a₀ b₀ D₀)
    (t₀ : Flake.Same D₀ E₀) :
    let pay := Chain.amount δ N x.cap u (envelope x.scale N h J L t w (z Z) Q) + 1
    ∃ D₁ E₁ key, Chain.Filled g.rows x.cap a b₁ D₁ ∧ Flake.Same D₁ E₁ ∧
      Journal.Stores (deck n b₁.state) L key ∧ Flake.rebuild δ ((A,k),E₀) E₁ pay ∧
      Flake.noted_run δ (((A,k),E₀),n,Journal.levels n b₀.state) (E₁,key) (pay+k*n) := by
  obtain ⟨D₁,E₁,m,g₁,a₁,w₁,j₁,b₂⟩ := v.both y f e Z r t₀
  rw [Nat.zero_add] at j₁ b₂
  have y₀ := le_amount (u:=u) (N:=N) δ y f.frame.height (ledger_bound (N:=N) (J:=J) (h:=h)
    (b₀:=b₀) (b₁:=b₁) (c:=c) (σ:=σ) (L:=L) (w:=w) (z₀:=z Z) l x.scale v.route.spent.1)
  exact ⟨_,_,_,g₁,a₁,w₁,⟨_,_,j₁,le_refl k,rfl,add_le_add y₀ le_rfl⟩,
    _,_,b₂,le_refl k,rfl,room_spent y₀ _⟩

end NR15.Ascent
