import NR15.Flag.CapeStamp
/-! A complete surviving interval is one whose layer immediately
above its top also survives. Then both endpoints are exact. -/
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

def kept (p : Level.Sound n x) (u : Log) (q : Slot x) :=
  0 < top q ∧ alive x u (hub p q) (top q-1)

include p₀ g₀ a
theorem alive.backs (v : alive x u i d) (w : alive x u i f)
    (e : (Aux.black x (spot x i d)).image σ ⊆ (Aux.black x (spot x i f)).image σ) :
    Aux.black x (spot x i d) ⊆ Aux.black x (spot x i f) := by
  intro j h
  obtain ⟨l,b,t⟩ := mem_image.mp (e (mem_image_of_mem σ h))
  have s : l = j := a.injective
    (alive.survives p₀ g₀ w (mem_filter.mp b).1)
    (alive.survives p₀ g₀ v (mem_filter.mp h).1) t
  exact s ▸ b

include p₁
theorem link.back (v : link x y u σ i d e) (w : link x y u σ i f g)
    (h : Level.stamp y (σ i) e = Level.stamp y (σ i) g) :
    Level.stamp x i d = Level.stamp x i f := by
  rw [v.key p₀ p₁ g₀ a,w.key p₀ p₁ g₀ a,real_key p₀ v.1.1,real_key p₀ w.1.1] at h
  have e := congrArg Prod.fst h
  have t : Level.head x i d = Level.head x i f := a.injective
    (alive.pivot p₀ g₀ v.1) (alive.pivot p₀ g₀ w.1) (congrArg Prod.snd h)
  rw [real_key p₀ v.1.1,real_key p₀ w.1.1]
  exact Prod.ext (le_antisymm (alive.backs p₀ g₀ a v.1 w.1 e.le)
    (alive.backs p₀ g₀ a w.1 v.1 e.ge)) t

theorem link.flip (v : link x y u σ i d e) (l : e ≤ g)
    (w : g < Level.extent y (σ i).val) :
    link x y u σ i (d+(g-e)) g ∧
      Level.stamp y (σ i) g = imageKey σ (Level.stamp x i (d+(g-e))) := by
  have e' := v.2
  have h := v.next p₀ g₀ a (f:=d+(g-e)) (g:=g) (by omega) (by omega) (by omega)
  exact ⟨h,h.key p₀ p₁ g₀ a⟩

theorem range_in (v : link x y u σ i d e) (l : e ≤ g)
    (h : Level.stamp x i d = key p₀ q)
    (j : Level.stamp y (σ i) e = key p₁ z)
    (u : top z ≤ g) (b : g ≤ bot z) (r : hub p₁ z = σ i) :
    top q ≤ d+(g-e) ∧ d+(g-e) ≤ bot q := by
  have t := wide (p:=p₁) u b
  have k : σ i ∈ Level.cell y g (hub p₁ z) := r ▸ resident p₁ t
  obtain ⟨v',_⟩ := v.flip p₀ p₁ g₀ a l (vicinity p₁ k t)
  have w := named p₁ u b k
  exact member_key p₀ v'.1.1 ((v'.back p₀ p₁ g₀ a v (w.trans j.symm)).trans h)

end NR15.Flag.Aux.Ridge

