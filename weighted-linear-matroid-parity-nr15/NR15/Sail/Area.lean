import NR15.Tariff.Path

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

def area (x : Meter.Source F n) (a : Old F n) := total x.scale (x.load a)

theorem drop (s : Meter.Step x u₁ u₀ pg i) :
    area x u₀ + x.scale.2.2 * (u₁.pile (u₁.owner i)).1 ≤ area x u₁ := by
  let C := Slope.cell u₁ i
  let t := (u₁.pile (u₁.owner i)).1
  have w : x.scale.2.2 ≤ mass x.scale C := s.hot.high.le
  have q := Nat.mul_le_mul_right t w
  rw [← total_flag,mul_comm (total _ _),← total_mul] at q
  unfold area
  apply le_trans (Nat.add_le_add_left q _)
  rw [← total_plus]
  apply total_le
  intro j
  by_cases y : j ∈ C
  · rw [Balance.flag,ite_eq_left y,mul_one,s.time y]
  rw [Balance.flag,ite_eq_right y,mul_zero,add_zero]
  obtain ⟨_,v,c,e⟩ := s.slot.actual
  rw [s.state.cost v c (e ▸ s.hot.high)]
  exact Nat.le_add_right ..

theorem along (a : Pursuit.Train x S book d u₁ u₀ i E k t) :
    area x u₀ + x.scale.2.2 * t ≤ area x u₁ := by
  induction a with
  | one _ _ w _ => exact drop w
  | more _ _ w _ ih =>
    have h := drop w
    rw [mul_add]
    omega

theorem spread (a : Descent.Route x strips d u₁ u₀ k t) :
    area x u₀ + x.scale.2.2 * t ≤ area x u₁ := by
  induction a with
  | nil => simp
  | cons v _ ih =>
    obtain ⟨_,_,_,w,_⟩ := v.data
    have := along w
    rw [mul_add]
    omega

theorem duration (a : Descent.Route x strips d u₁ u₀ k t) :
    x.scale.2.2 * t ≤ mass x.scale (Set.univ : Set (Fin n)) * x.cap := by
  apply le_trans ((Nat.le_add_left _ _).trans (spread a))
  rw [← total_flag,mul_comm,← total_mul]
  apply total_le
  intro i
  simp only [Balance.flag,Set.mem_univ,↓reduceIte,mul_one]
  exact (Nat.le_add_left _ _).trans (a.starts.room i)


end NR15.Sail
