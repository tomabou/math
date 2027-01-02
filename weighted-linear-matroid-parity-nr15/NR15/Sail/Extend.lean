import NR15.Span.Process

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Sail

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

theorem extend (w : Look A z P) (a : Dune.Placed q f z A P)
    (v : (stroke w).Valid) (h : Marked C f) (p : Scale) (j : Fin n) :
    Meter.value (Meter.mark p) (stroke w).right j ≤
      Meter.value (Meter.mark p) (stroke w).left j + elapsed z * flag C j := by
  by_cases b : j ∈ C
  · rw [show flag C j = 1 from ite_eq_left b,mul_one]
    by_cases g : w.guide.stage.level j = 2
    · have y := hot w v g (Meter.mark p)
      exact y.trans (Nat.add_le_add_left (by unfold Meter.mark; split <;> simp) _)
    exact (cold w v g (Meter.mark p)).trans (Nat.le_add_right ..)
  have d : (stroke w).right.pole j = (stroke w).left.pole j :=
    a.pile_off (Bool.eq_false_iff.mpr (mt (h j).mp b))
  rw [(idle v d).2]
  exact Nat.le_add_right ..

theorem series (h : Marked C f) (l : Crown.Relates q f zs L)
    (x : Trail a a₁ L) (p : Scale) (j : Fin n) :
    Meter.value (Meter.mark p) a₁ j ≤ Meter.value (Meter.mark p) a j +
      elapsedAll zs * flag C j := by
  induction l generalizing a a₁ with
  | nil =>
    cases x
    simp [elapsedAll]
  | @cons _ _ _ _ _ _ _ y ys L w r _ ih =>
    cases x with
    | cons e v =>
      have t := extend w r e h p j
      have u := ih v
      rw [show elapsedAll (y::ys) = elapsed y + elapsedAll ys from rfl,Nat.add_mul]
      omega


end NR15.Sail
