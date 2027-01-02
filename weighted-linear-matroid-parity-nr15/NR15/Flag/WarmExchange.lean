import NR15.Flag.WarmRows

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Ridge
open NR53 NR53.Packing NR53.Phys NR53.Phys.Bands Finset NR15.Run
open NR53.Front (Cabinet)
open NR15.Tier.Fold
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n d k l m b N R H h : ℕ}
  {x : Cabinet F} {i j : Fin n}
  {q r : Slot x} {p : Level.Sound n x}

variable {y : Cabinet F} {p' : Level.Sound m y} {z : Slot y}
    {σ : Fin n → Fin m} {u : Log} {Z : Set (Fin n)}
    {e g : ℕ}
    (p₀ : Level.Sound n x) (p₁ : Level.Sound m y)
    (g₀ : Ordered.Growing n x 0)
    (a : Retained x y u σ Z)

variable (v : Lift p₀ p₁ u σ q z)

open NR53.Front NR53.Phys.Drain NR53.Branched.Rescan.Period NR53.Skew
open Ordered NR53.Wedge NR53.Skew.Hubs
variable {E : Pullback F n} {E' : Pullback F m}
    {L L' K K' : Type} [DecidableEq L] [DecidableEq L']
    {τ : Reprice.Task K n} {τ' : Reprice.Task K' m}
    {A : Matrix (Fin n) (Fin n) F} {A' : Matrix (Fin m) (Fin m) F}
    {f : L → K} {pay : L → ℤ} {f' : L' → K'} {pay' : L' → ℤ}
    {s : Fin n → ℤ} {s' : Fin m → ℤ}
    {V : Publication F n L} {V' : Publication F m L'}
    {alt : Alt A} {alt' : Alt A'}
    (g₁ : Ordered.Growing m y 0)
    (b₀ : Bound.Broad n x) (b₁ : Bound.Broad m y)
    (w₀ : Tide x A τ f pay s V alt E 0)
    (w₁ : Tide y A' τ' f' pay' s' V' alt' E' 0)
    {P : (Fin n → F) →ₗ[F] (Fin m → F)}
    (map : ∀ i, Aux.survives x u i → P (axis F i) = axis F (σ i))


/-- Either direction of the change-of-coordinates equation, restricted
to rows supported in the retained branch. -/
def Exchange (x y : Cabinet F) (p₀ : Level.Sound n x)
    (q : Slot x) (z : Slot y)
    (E : Pullback F n) (E' : Pullback F m) (σ : Fin n → Fin m)
    (P : (Fin n → F) →ₗ[F] (Fin m → F)) :=
  ∀ d e, top q ≤ d → top q + e = top z+d →
    ∀ X : Fin n → F, (∀ j, X j ≠ 0 → j ∈ Body p₀ q) →
    ∀ Y : Fin m → F, E' e Y = P (E d X) ↔ Y = send F σ X

include p₀ p₁ g₀ a v g₁ b₀ b₁ w₀ w₁ map in
theorem Lift.exchange : Exchange x y p₀ q z E E' σ P := by
  intro d e t h X f Y
  rw [v.rows_at p₀ p₁ g₀ a g₁ b₀ b₁ w₀ w₁ map t h f]
  exact (w₁.injective e).eq_iff

variable (ex : Exchange x y p₀ q z E E' σ P)
include ex

theorem Exchange.bottom (X : Fin n → F) (f : ∀ j, X j ≠ 0 → j ∈ NR15.Tier.Fold.Core p₀ q)
    (Y : Fin m → F) (time : top q + bot z = top z + bot q) :
    E' (bot z) Y = P (E (bot q) X) ↔ Y = send F σ X :=
  ex _ _ (depth p₀ q) time X (fun i h => shrink p₀ _ (f i h)) Y

theorem Exchange.post (X : Fin n → F) (f : ∀ j, X j ≠ 0 → j ∈ NR15.Tier.Fold.Core p₀ q)
    (Y : Fin m → F) (time : top q + bot z = top z + bot q) :
    E' (bot z+1) Y = P (E (bot q+1) X) ↔ Y = send F σ X :=
  ex _ _ ((depth p₀ q).trans (Nat.le_succ _)) (by omega) X
    (fun i h => shrink p₀ _ (f i h)) Y

theorem Exchange.high (X : Fin n → F) (f : ∀ j, X j ≠ 0 → j ∈ Body p₀ q)
    (Y : Fin m → F) :
    E' (top z) Y = P (E (top q) X) ↔ Y = send F σ X :=
  ex _ _ le_rfl (add_comm _ _) X f Y

end NR15.Flag.Aux.Ridge
