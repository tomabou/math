import NR15.Flag.CapeLift
/-! Local dimensions and compressed time are preserved. -/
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
include v

theorem length : top q + bot z = top z + bot q := by
  have := v.start.2
  have := v.stop.2
  omega

theorem one {z' : Slot y} (w : Lift p₀ p₁ u σ q z') : z = z' := by
  have h : top z = top z' := Nat.add_right_cancel (v.start.2.trans w.start.2.symm)
  exact common p₁ le_rfl (depth p₁ z) h.ge (h.le.trans (depth p₁ z')) (v.pin.trans w.pin.symm)

include g₀ a

theorem corr (l : top q ≤ d) (t : d ≤ bot q) (h : top q+e = top z+d) :
    Corresponds x y σ (hub p₀ q,d) (hub p₁ z,e) := by
  have w := v.start.next p₀ g₀ a l (belongs p₀ l t) h
  have b := w.carries p₀ g₀ a
  rwa [spot_eq p₀ (resident p₀ (wide l t)),pivot p₀ l t,← v.pin] at b

theorem mark (l : top q ≤ d) (t : d ≤ bot q) :
    (hub p₀ q,d) ∈ nodes n x ∧ keeps u (hub p₀ q,d) := by
  have w := alive.next p₀ g₀ a v.start.1 l (belongs p₀ l t)
  have z := And.intro (alive.node p₀ g₀ w) w.2
  rwa [spot_eq p₀ (resident p₀ (wide l t))] at z

theorem body : (Body p₀ q).image σ = Body p₁ z :=
  (v.corr p₀ p₁ g₀ a le_rfl (depth p₀ q) (add_comm _ _)).space

theorem core : (Core p₀ q).image σ = Core p₁ z :=
  (v.corr p₀ p₁ g₀ a (depth p₀ q) le_rfl (v.length p₀ p₁)).space

theorem starts : Corresponds x y σ (hub p₀ q,top q) (hub p₁ z,top z) :=
  v.corr p₀ p₁ g₀ a le_rfl (depth p₀ q) (add_comm _ _)

theorem ends : Corresponds x y σ (hub p₀ q,bot q) (hub p₁ z,bot z) :=
  v.corr p₀ p₁ g₀ a (depth p₀ q) le_rfl (v.length p₀ p₁)

theorem survives (l : i ∈ Body p₀ q) : Aux.survives x u i :=
  ⟨_,(v.mark p₀ p₁ g₀ a le_rfl (depth p₀ q)).1,
    (v.mark p₀ p₁ g₀ a le_rfl (depth p₀ q)).2,l⟩

theorem inj : Set.InjOn σ (Body p₀ q) :=
  fun _ h _ t => a.injective (v.survives p₀ p₁ g₀ a h) (v.survives p₀ p₁ g₀ a t)

theorem width : #(Body p₁ z) = #(Body p₀ q) := by
  rw [← v.body p₀ p₁ g₀ a,card_image_iff.mpr (v.inj p₀ p₁ g₀ a)]

theorem rows : dark p₁ z = dark p₀ q := by
  have w := v.start.black p₀ p₁ g₀ a
  rw [spot_eq p₀ (in_body.mp (home p₀ q)),← v.pin,spot_eq p₁ (in_body.mp (home p₁ z))] at w
  change #(Aux.black y (hub p₁ z,top z)) = _
  rw [← w,card_image_iff.mpr ?_]
  · rfl
  exact (v.inj p₀ p₁ g₀ a).mono (filter_subset _ _)

theorem level : rank p₁ z = rank p₀ q := by
  rw [rank,rank,lev,lev,shade,shade,v.width p₀ p₁ g₀ a,v.rows p₀ p₁ g₀ a]

end Lift
end NR15.Flag.Aux.Ridge

