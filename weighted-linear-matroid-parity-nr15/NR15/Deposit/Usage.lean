import NR15.Peak.Spend
import NR15.Ascent.Price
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

def weight (x : Meter.Source F n) := mass x.scale (Set.univ : Set (Fin n))
def depth (x : Meter.Source F n) := 3*(logFactor (weight x)+1)
def extra (x : Meter.Source F n) :=
  4*weight x*depth x + 5*(n+1)*(x.hit.toFinset.card*x.cap)
def cost (x : Meter.Source F n) (N h Q : ℕ) :=
  extra x + 4*(N*(x.hit.toFinset.card*x.cap)) +
    h*Q + h*(32*(x.hit.toFinset.card*depth x))

theorem receive (a : Ascent.Rise x g₀ strips d u₁ u₀ k t b₀ b₁ L u fee miss)
    (e : Balance.Rules x g₀)
    (c : load x.scale (deck n b₀.state) ≤ load x.scale (Meter.system u₀)) :
    load x.scale (deck n b₁.state) + usage x.scale L u fee ≤
      load x.scale (Meter.system u₁) + extra x := by
  have q := Balance.fold a e
  have v : support x.scale (deck n b₁.state) ≤ 2*(weight x*depth x) := by
    unfold support
    apply Nat.mul_le_mul_left
    refine (Balance.top_le ..).trans ?_
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (Descent.dyadic_le _)
  have y : Descent.credit x u₁ ≤ weight x*depth x := Descent.potential x u₁
  have t₀ := Nat.mul_le_mul_left (5*(n+1)) a.route.limit
  unfold bound at q
  unfold extra
  rw [Nat.mul_assoc 4]
  omega


end NR15.Deposit
