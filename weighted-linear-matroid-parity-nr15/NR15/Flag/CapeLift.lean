import NR15.Flag.CapeInterval
/-! Exact relocation of each retained compressed slot. -/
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

structure Lift (p₀ : Level.Sound n x) (p₁ : Level.Sound m y) (u : Log)
    (σ : Fin n → Fin m) (q : Slot x) (z : Slot y) : Prop where
  safe : kept p₀ u q
  start : link x y u σ (hub p₀ q) (top q) (top z)
  stop : link x y u σ (hub p₀ q) (bot q) (bot z)
  pin : hub p₁ z = σ (hub p₀ q)

theorem pivot (p : Level.Sound n x) (a : top q ≤ d) (b : d ≤ bot q) :
    Level.head x (hub p q) d = hub p q :=
  congrArg Prod.fst (spot_eq p (resident p (wide a b)))

theorem belongs (p : Level.Sound n x) (a : top q ≤ d) (b : d ≤ bot q) :
    d < Level.extent x (hub p q).val :=
  vicinity p (resident p (wide a b)) (wide a b)

include p₀ p₁ g₀ a

theorem relocate (v : kept p₀ u q) :
    ∃ z, Lift p₀ p₁ u σ q z := by
  let i := hub p₀ q
  let e := depthAt x y u (spot x i (top q-1))
  let d := depthAt x y u (spot x i (top q))
  let g := depthAt x y u (spot x i (bot q))
  have hb : link x y u σ i (top q-1) e := alive.there p₀ g₀ a v.2
  have h : link x y u σ i (top q) d :=
    alive.there p₀ g₀ a (alive.next p₀ g₀ a v.2 (Nat.sub_le ..)
      (belongs p₀ le_rfl (depth p₀ q)))
  have m : link x y u σ i (bot q) g :=
    alive.there p₀ g₀ a (alive.next p₀ g₀ a h.1 (depth p₀ q)
      (belongs p₀ (depth p₀ q) le_rfl))
  have T : Level.stamp x i (top q) = key p₀ q := (catalog (home p₀ q)).1
  have S : Level.stamp x i (bot q) = key p₀ q :=
    named p₀ (depth p₀ q) le_rfl (in_core.mp (bottom p₀ q))
  obtain ⟨z,⟨c,r,l⟩,_⟩ := unique p₁ (members p₁ h.bound).2
  have j : hub p₁ z = σ i :=
    c.trans ((h.hub p₀ p₁ g₀ a).trans (congrArg σ (pivot p₀ le_rfl (depth p₀ q))))
  have n : Level.stamp y (σ i) d = key p₁ z := named p₁ r l (by rw [← j];exact resident p₁ (wide r l))
  have t : top z = d := by
    have s : e + 1 = d := by
      have := hb.2;have := h.2;have := v.1;omega
    by_contra! w
    have u : top z ≤ e := by omega
    have b : e ≤ bot z := by omega
    have y : Level.stamp y (σ i) e = key p₁ z :=
      named p₁ u b (by rw [← j];exact resident p₁ (wide u b))
    have z₀ := (hb.back p₀ p₁ g₀ a h (y.trans n.symm)).trans T
    have z₁ := (member_key p₀ hb.1.1 z₀).1
    have := v.1
    omega
  have b : bot z = g := by
    have k : Level.stamp y (σ i) g = key p₁ z := by
      rw [← n,m.key p₀ p₁ g₀ a,h.key p₀ p₁ g₀ a,S,T]
    have s := (member_key p₁ m.bound k).2
    have f := (range_in p₀ p₁ g₀ a h l T n (depth p₁ z) le_rfl j).2
    have := h.2;have := m.2;omega
  exact ⟨z,v,t.symm ▸ h,b.symm ▸ m,j⟩

end NR15.Flag.Aux.Ridge

