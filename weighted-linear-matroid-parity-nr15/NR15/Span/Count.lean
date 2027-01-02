import NR15.Span.Mass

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

theorem mass_count (v : Trail a₀ a₁ L) (a : m ∈ Z) (p : Scale) (S : Set (Fin n)) :
    mass p S * Ascent.missing p S Z L ≤ 2 * total p (debt Z m L) := by
  induction v with
  | nil => simp [Ascent.missing,Volume.hits]
  | @cons _ e L h _ ih =>
    have t := half h a p S
    have y : debt Z m (e::L) = fun j => debit Z m e j + debt Z m L j := by
      ext j
      by_cases q : j ∈ Z <;> simp [debt,debit,loss,q]
    rw [show Ascent.missing p S Z (e::L) = Volume.bare (placed p S) Z e +
      Ascent.missing p S Z L from rfl,y,total_plus,mul_add,mul_add 2]
    exact Nat.add_le_add t ih

theorem quiet_loss (v : Trail a₀ a₁ L) (a : Quiet L j) (m : Fin n) : loss m L j = 0 := by
  induction v with
  | nil => rfl
  | @cons _ e L h _ ih =>
    have u := (a e List.mem_cons_self).2
    have w := h.exclusive j
    have r := h.height j
    have z : e.rise j = 0 := by omega
    rw [show loss m (e::L) j = gap m e j + loss m L j from rfl,gap,z,ite_self,
      ih (fun l k => a _ (List.mem_cons_of_mem _ k)),add_zero]


end NR15.Reach
