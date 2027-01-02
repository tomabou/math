import NR15.Span.Local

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

theorem round (q : Ascent.Round x g₀ s u₁ u₀ i t b₀ b₁ L u)
    (e : g₀.color = x.color) (a : Cover x Z)
    (y : Distance x k u₀ b₀) (h : Distance x k u₁ b₁) :
    Ascent.missing x.scale (Slope.cell u₁ i) Z L ≤ 4*k*count x (Slope.cell u₁ i) := by
  obtain ⟨m,g,v,w⟩ := minor.round q e
  have t := total_le x.scale (loss_le q y h g v w a)
  rw [total_mul,total_flag] at t
  have z := mass_count q.course.trail (a _ g _ rfl) x.scale (Slope.cell u₁ i)
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.zero_lt_of_lt q.large)
  apply z.trans
  exact (Nat.mul_le_mul_left 2 t).trans (le_of_eq (by ring))

theorem add (q : Ascent.Round x g₀ s u₁ u₀ i t b₀ b₁ L u)
    (e : g₀.color = x.color) (a : Cover x Z)
    (y : Distance x k u₀ b₀) (h : Distance x k u₁ b₁) :
    4*k*reserve x u₀ + Ascent.missing x.scale (Slope.cell u₁ i) Z L ≤ 4*k*reserve x u₁ := by
  have j := Nat.mul_le_mul_left (4*k) (decrease q.plan)
  rw [mul_add] at j
  exact (Nat.add_le_add_left (round q e a y h) _).trans j

theorem global {P : Old F n → New F n → Prop}
    (r : Ascent.Rise x g₀ strips d u₁ u₀ k t b₀ b₁ L u fee miss)
    (e : g₀.color = x.color) (a : Cover x Z)
    (base : P u₀ b₀)
    (grow : ∀ {s a a₀ i t b₀ b₁ L u}, Ascent.Round x g₀ s a a₀ i t b₀ b₁ L u →
       P a₀ b₀ → P a b₁) (eval : ∀ {a b}, P a b → Distance x l a b) :
    P u₁ b₁ ∧ 4*l*reserve x u₀ + miss Z ≤ 4*l*reserve x u₁ := by
  induction r with
  | nil => exact ⟨base,by simp⟩
  | cons _ q ih =>
    obtain ⟨h,c⟩ := ih base
    have h' := grow q h
    have j := add q e a (eval h) (eval h')
    exact ⟨h',by simp only; omega⟩

end NR15.Reach
