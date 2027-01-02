import NR15.Flag.WarmDepth

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Ridge
open NR53 NR53.Packing NR53.Phys NR53.Phys.Bands Finset NR15.Run
open NR53.Front (Cabinet)
open NR15.Tier.Fold
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n d f k l m b N R H h : ℕ}
  {x : Cabinet F} {i j : Fin n}
  {q r s : Slot x} {p : Level.Sound n x}

variable {y : Cabinet F} {p' : Level.Sound m y} {z : Slot y}
    {σ : Fin n → Fin m} {u : Log} {Z : Set (Fin n)}
    {e g : ℕ}
    (p₀ : Level.Sound n x) (p₁ : Level.Sound m y)
    (g₀ : Ordered.Growing n x 0)
    (a : Retained x y u σ Z)

variable (v : Lift p₀ p₁ u σ q z)

namespace Lift
open Ordered
include p₀ p₁ g₀ a v

theorem older (b : i ∈ Body p₀ q) (s : top q ≤ d) (h : d ≤ Level.extent x i.val) :
    alive x u i (d-1) := by
  have o := v.safe.2
  have p := members p₀ o.1
  have m := within p₀ (Set.mem_toFinset.mp p.1) (in_body.mp (home p₀ q))
    (Nat.sub_le _ 1) (in_body.mp b)
  change i ∈ Level.cell x (top q-1) (Level.head x (hub p₀ q) (top q-1)) at m
  have l : alive x u i (top q-1) := by
    refine ⟨vicinity p₀ m p.2,?_⟩
    rw [spot_eq p₀ m]; exact o.2
  exact l.next p₀ g₀ a (Nat.sub_le_sub_right s _) (by have := v.safe.1;omega)

theorem wage (b : i ∈ Body p₀ q) (s : top q ≤ d)
    (h : d ≤ Level.extent x i.val) (eq : top q + e = top z + d) :
    Slice.wage x d i.val = Slice.wage y e (σ i).val := by
  have m := v.older p₀ p₁ g₀ a b s h
  have l := m.there p₀ g₀ a
  have a₀ : d-1+1 = d := Nat.sub_add_cancel ((Nat.succ_le_of_lt v.safe.1).trans s)
  have a₁ : depthAt x y u (spot x i (d-1))+1 = e := by
    have := l.2
    have := (v.linked p₀ p₁ g₀ a b).2
    omega
  have t := (l.carries p₀ g₀ a).rate i (members p₀ m.1).1
  change Slice.wage x (d-1+1) i.val =
    Slice.wage y (depthAt x y u (spot x i (d-1))+1) (σ i).val at t
  rwa [a₀,a₁] at t

theorem top_wage (b : i ∈ Body p₀ q) :
    Slice.wage x (top q) i.val = Slice.wage y (top z) (σ i).val :=
  v.wage p₀ p₁ g₀ a b le_rfl (v.linked p₀ p₁ g₀ a b).1.1.le (add_comm _ _)

theorem bottom_wage (b : i ∈ NR15.Tier.Fold.Core p₀ q) :
    Slice.wage x (bot q) i.val = Slice.wage y (bot z) (σ i).val :=
  v.wage p₀ p₁ g₀ a (shrink p₀ q b) (depth p₀ q)
    (vicinity p₀ (in_core.mp b) (wide (depth p₀ q) le_rfl)).le (v.length p₀ p₁)

theorem bottom_coeff (b : i ∈ NR15.Tier.Fold.Core p₀ q) :
    Slice.scalar x (bot q) i.val = Slice.scalar y (bot z) (σ i).val :=
  (v.exact_layer p₀ p₁ g₀ a (shrink p₀ q b) (depth p₀ q)
    (vicinity p₀ (in_core.mp b) (wide (depth p₀ q) le_rfl)) (v.length p₀ p₁)).2

end Lift
end NR15.Flag.Aux.Ridge
