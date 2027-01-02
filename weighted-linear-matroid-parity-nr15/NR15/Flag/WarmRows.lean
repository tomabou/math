import NR15.Flag.WarmDepth
import NR15.Flag.WarmAxis
import NR15.Flag.AuxRename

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

namespace Lift
include p₀ p₁ g₀ a v g₁ b₀ b₁ w₀ w₁ map

theorem axis_at (t : top q ≤ d) (eq : top q+e = top z+d)
    (b : i ∈ Body p₀ q) :
    P (E d (axis F i)) = E' e (axis F (σ i)) := by
  let bound := ∑ i : Fin n, Level.depth x i.val
  induction d using WellFounded.induction (measure (fun d => bound-d)).wf generalizing e i with
  | h d ih =>
    have len := (v.linked p₀ p₁ g₀ a b).2
    have t₀ := w₀.exact p₀ b₀ g₀ i
    have t₁ := w₁.exact p₁ b₁ g₁ (σ i)
    by_cases r : d < Level.depth x i.val
    · have r' : e < Level.depth y (σ i).val := by omega
      have stop : Level.depth x i.val ≤ bound :=
        single_le_sum (f:=fun i : Fin n => Level.depth x i.val) (fun _ _ => Nat.zero_le _) (mem_univ i)
      have l : (measure (fun d => bound-d)).rel (d+1) d := by
        change bound-(d+1) < bound-d
        omega
      have m : d < Level.extent x i.val := by omega
      have v₁ := v.inside p₀ p₁ g₀ a b t m
      have e' : top q+(e+1) = top z+(d+1) := by omega
      obtain ⟨p,t'⟩ := v.exact_layer p₀ p₁ g₀ a b t m eq
      rw [w₀.step_axis p₀ i r,w₁.step_axis p₁ _ r',map_add,map_smul,t',p,
        ih _ l (t.trans (Nat.le_succ d)) e' b,ih _ l (t.trans (Nat.le_succ d)) e' v₁]
    rw [w₀.stop _ (Nat.zero_le _) _ (le_of_not_gt r),
      w₁.stop _ (Nat.zero_le _) _ (by omega),map _ (v.survives p₀ p₁ g₀ a b)]

theorem rows_at (t : top q ≤ d) (eq : top q + e = top z+d)
    {X : Fin n → F} (u : ∀ j, X j ≠ 0 → j ∈ Body p₀ q) :
    P (E d X) = E' e (send F σ X) := by
  apply localized (A:=P.comp (E d)) (B:=(E' e).comp (send F σ))
    (show X ∈ zone F (↑(Body p₀ q) : Set (Fin n)) from zone_iff.mpr u)
  intro j h
  rw [LinearMap.comp_apply,LinearMap.comp_apply,send_axis]
  exact v.axis_at p₀ p₁ g₀ a g₁ b₀ b₁ w₀ w₁ map t eq h

end Lift
end NR15.Flag.Aux.Ridge
