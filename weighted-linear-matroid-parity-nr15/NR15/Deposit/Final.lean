import NR15.Deposit.Scale
import NR15.Tower.Complete
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Deposit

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
variable {C₀ : Matrix (Fin n) (Fin n) F} {Z : List (Fin n)}
  {Q J₀ e₀ : ℕ} {τ : ℝ} {α : Spin.Structure (Fin n)} {κ : Spin.Archive F (Fin n)}
  {D₀ D₁ : Chain.Desk F}

theorem final [NeZero n] (a : Good g₀ u₁ b₁) :
    Volume.End (Tower.stored n b₁.state) (deck n b₁.state) (deck n b₁.state) []
      g₀.color (leafPrice n b₁.state) (leafPrice n b₁.state) := by
  obtain ⟨v,h⟩ := a.holds
  obtain ⟨M,l,_⟩ := h.table
  have r := Leaflet.roots_from_level l
  have j : Ridge.Aligned (deck n b₁.state) := Leaflet.aligned r
  have m := Crown.formation l.listed j a.totals
  rw [h.side] at m
  exact ⟨.nil j,m,Tower.complete (congrArg Prod.fst h.width) l.typed r a.totals⟩

theorem rules (a : Ascent.Shape x g₀ N h J₀) (c : x.color = g₀.color)
    (l : 8 ≤ x.scale.2.2) [NeZero n] : Balance.Rules x g₀ :=
  ⟨c.symm,a.frame.unit,a.frame.dark,a.frame.mark,NeZero.pos _,l⟩

theorem combine {z A B : ℝ} {m o e f : ℕ} (y : 0 ≤ z) (w : A ≤ z)
    (c : B ≤ A*e) (h : o + e ≤ m + f) :
    B + 1 + z*o ≤ z*m + z*f + 1 := by
  have q := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr h) y
  rw [Nat.cast_add,Nat.cast_add,mul_add,mul_add] at q
  have g := c.trans (mul_le_mul_of_nonneg_right w (Nat.cast_nonneg _))
  linarith


end NR15.Deposit
