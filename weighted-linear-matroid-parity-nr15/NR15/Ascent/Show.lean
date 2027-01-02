import NR15.Ascent.Round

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

structure Shape (x : Source F n) (g : Actual.Middle.Target F X n) (N h J : ℕ) : Prop where
  frame : Chain.Stage x.scale g.color g.rows x.cap N h J
  heavy : 2*h ≤ x.scale.2.2

theorem Shape.stage (v : Shape x g N h J) (e : x.scale.2.2 < Mouth.mass x.scale S) :
    Chain.Stage (placed x.scale S) g.color g.rows x.cap N h J := by
  have u := v.frame
  have r : h ≤ (placed x.scale S).2.2 := by
    change h ≤ (Mouth.mass x.scale S + 1)/2
    have := v.heavy
    omega
  exact ⟨⟨u.color,u.low,u.height,u.wide,u.tall,u.box,u.slab,r,u.mark,u.dark,u.unit⟩,u.room⟩

theorem half (p : Mouth.Scale) (S : Set (Fin n)) :
    Mouth.mass (placed p S) S ≤ 2*(placed p S).2.2 := by
  change Mouth.mass p S ≤ 2*((Mouth.mass p S + 1)/2)
  omega

theorem sum_amount (δ : ℝ) (N H u v y z : ℕ) :
    Chain.amount δ N H u y + Chain.amount δ N H v z = Chain.amount δ N H (u+v) (y+z) := by
  unfold Chain.amount Handoff.bid
  rw [Nat.cast_add,Nat.cast_add]
  ring

theorem le_amount (δ : ℝ) (l : 0 ≤ δ) (y : 0 < H)
    (r : w₀ ≤ w) : Chain.amount δ N H u w₀ ≤ Chain.amount δ N H u w :=
  add_le_add le_rfl (mul_le_mul_of_nonneg_left (bid_mono l y r) (by positivity))


end NR15.Ascent
