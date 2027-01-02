import NR15.Flag.CapeMap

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

theorem linked (b : i ∈ Body p₀ q) :
    link x y u σ i (top q) (top z) := by
  obtain ⟨_,h⟩ := v.mark p₀ p₁ g₀ a le_rfl (depth p₀ q)
  have r := (v.starts p₀ p₁ g₀ a).depth _ b
  exact ⟨⟨vicinity p₀ (in_body.mp b) (wide le_rfl (depth p₀ q)),by
    rw [spot_eq p₀ (in_body.mp b)];exact h⟩,r.symm⟩

theorem inside (b : i ∈ Body p₀ q) (s : top q ≤ d) (r : d < Level.extent x i.val) :
    Level.head x i d ∈ Body p₀ q :=
  in_body.mpr (within p₀ (in_body.mp b) (Set.mem_toFinset.mp (members p₀ r).1)
      s (resident p₀ (members p₀ r).2))

theorem exact_layer (b : i ∈ Body p₀ q) (s : top q ≤ d)
    (r : d < Level.extent x i.val) (eq : top q + e = top z + d) :
    Level.head y (σ i) e = σ (Level.head x i d) ∧
      Slice.scalar x d i.val = Slice.scalar y e (σ i).val := by
  have t := (v.linked p₀ p₁ g₀ a b).next p₀ g₀ a s r eq
  refine ⟨t.hub p₀ p₁ g₀ a,?_⟩
  have s₀ := v.safe.2
  have low : top q-1 < d := (Nat.sub_lt v.safe.1 Nat.one_pos).trans_le s
  have pin := v.inside p₀ p₁ g₀ a b s r
  have j := members p₀ s₀.1
  have m := within p₀ (Set.mem_toFinset.mp j.1)
    (in_body.mp (home p₀ q)) (Nat.sub_le _ 1) (in_body.mp pin)
  have z₀ := (a.suffix _ (s₀.node p₀ g₀) s₀.2 _ (t.1.node p₀ g₀)
    low (Set.mem_toFinset.mpr m)).2 i (members p₀ r).1
  rwa [t.exact p₀ g₀ a] at z₀

end Lift
end NR15.Flag.Aux.Ridge
