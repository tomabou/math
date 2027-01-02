import NR15.Deposit.Usage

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

theorem actual (a : Ascent.Rise x g₀ strips d u₁ u₀ k t b₀ b₁ L u fee miss)
    (e : Balance.Rules x g₀)
    (c : load x.scale (deck n b₀.state) ≤ load x.scale (Meter.system u₀))
    (v : miss Z ≤ 32*Reach.reserve x u₁)
    (N h Q : ℕ) :
    load x.scale (deck n b₁.state) + (u + Volume.fallen x.scale L + fee +
      4*(N*t) + h*Q + h*(miss Z)) ≤ load x.scale (Meter.system u₁) + cost x N h Q := by
  have m := receive a e c
  have g : Reach.reserve x u₁ ≤ x.hit.toFinset.card*depth x := Reach.initial x u₁
  have q := Nat.mul_le_mul_left h (v.trans (Nat.mul_le_mul_left _ g))
  have y := Nat.mul_le_mul_left N a.route.limit
  unfold usage at m
  unfold cost
  omega

theorem forward (p : Scale) (L : List (Stroke F n)) (J N h t fee u v Q : ℕ) :
    u + Ascent.envelope p N h J L t fee v Q ≤
      (J+1)*(u + Volume.fallen p L + fee + 4*(N*t) + h*Q + h*v) := by
  have e : Volume.fallen p L + h*Q + h*v ≤ u + Volume.fallen p L + fee + 4*(N*t) + h*Q + h*v := by omega
  rw [Ascent.envelope,Nat.add_mul,one_mul]
  have := Nat.mul_le_mul_left J e
  omega

def multiplier (τ : ℝ) (N H J : ℕ) :=
  ((logFactor N:ℝ) + 1)*Volume.rate τ N H * ((J:ℝ) + 1)

theorem scaled (y : 0 ≤ τ) (l : 0 < H) (p : Scale) (L : List (Stroke F n))
    (J N h t fee u v Q : ℕ) :
    Chain.amount τ N H u (Ascent.envelope p N h J L t fee v Q) ≤
      multiplier τ N H J * ((u + Volume.fallen p L + fee + 4*(N*t) + h*Q + h*v : ℕ):ℝ) := by
  let e := Ascent.envelope p N h J L t fee v Q
  let a := ((logFactor N:ℝ) + 1) * Volume.rate τ N H
  have b : 1 ≤ a := one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_left (Nat.cast_nonneg _)) (Volume.rate_pos y l _)
  rw [Chain.amount,bid,← mul_assoc,multiplier,mul_assoc _ ((J:ℝ)+1)]
  apply le_trans (add_le_add_left (le_mul_of_one_le_left (Nat.cast_nonneg _) b) _)
  rw [← mul_add]
  change a * _ ≤ a * _
  rw [← Nat.cast_one (R:=ℝ),← Nat.cast_add,← Nat.cast_add,← Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (forward ..)) (zero_le_one.trans b)


end NR15.Deposit
