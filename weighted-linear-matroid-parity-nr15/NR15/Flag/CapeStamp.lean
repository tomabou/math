import NR15.Flag.CapeNode
/-! A retained stamp can be compared using either coordinate
system, including at the two neighbouring depths. -/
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

def imageKey (σ : Fin n → Fin m) (k : Key n) : Key m :=
  (k.1.image σ,σ k.2)

theorem real_key (p : Level.Sound n x) (v : d < Level.extent x i.val) :
    Level.stamp x i d = (Aux.black x (spot x i d),Level.head x i d) := by
  have u := Level.big_depth p ((Level.extent_iff p).mp v)
  rw [Level.stamp,Level.area p u,← black_eq]
  rfl

theorem named (p : Level.Sound n x) (t : top q ≤ d) (w : d ≤ bot q)
    (v : i ∈ Level.cell x d (hub p q)) : Level.stamp x i d = key p q := by
  rw [real_key p (vicinity p v (wide t w)),spot_eq p v]
  exact Prod.ext (same t w) (congrArg Prod.fst (spot_eq p v))

theorem member_key (p : Level.Sound n x) (v : d < Level.extent x i.val)
    (w : Level.stamp x i d = key p q) :
    top q ≤ d ∧ d ≤ bot q := by
  obtain ⟨r,⟨h,l,k⟩,_⟩ := unique p (members p v).2
  have m : i ∈ Level.cell x d (hub p r) := by
    rw [h]
    exact Set.mem_toFinset.mp (members p v).1
  have e : key p r = key p q := (named p l k m).symm.trans w
  have z : r = q := Fin.ext ((key_slot p r).unique p (e.symm ▸ key_slot p q))
  exact z ▸ And.intro l k

theorem link.bound (v : link x y u σ i d e) : e < Level.extent y (σ i).val := by
  have := v.1.1
  have := v.2
  omega

include p₀ g₀ a
theorem link.carries (v : link x y u σ i d e) :
    Corresponds x y σ (spot x i d) (σ (Level.head x i d),e) := by
  have w := a.aligned _ (alive.node p₀ g₀ v.1) v.1.2
  rwa [target,v.exact p₀ g₀ a] at w

include p₁
theorem link.hub (v : link x y u σ i d e) :
    Level.head y (σ i) e = σ (Level.head x i d) := by
  have w := (v.carries p₀ g₀ a).space
  have b := mem_image_of_mem σ (members p₀ v.1.1).1
  rw [w] at b
  exact congrArg Prod.fst (spot_eq p₁ (Set.mem_toFinset.mp b))

theorem link.black (v : link x y u σ i d e) :
    (Aux.black x (spot x i d)).image σ = Aux.black y (spot y (σ i) e) := by
  have w := (v.carries p₀ g₀ a).space
  have z : spot y (σ i) e = (σ (Level.head x i d),e) :=
    Prod.ext (v.hub p₀ p₁ g₀ a) rfl
  rw [Aux.black,Aux.black,z,← w]
  ext j
  constructor
  · rintro b
    obtain ⟨l,h,rfl⟩ := mem_image.mp b
    obtain ⟨l₀,l₁⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_image_of_mem σ l₀,
      (a.color _ (alive.survives p₀ g₀ v.1 l₀)).mp l₁⟩
  intro b
  obtain ⟨h₀,g⟩ := mem_filter.mp b
  obtain ⟨l,h,rfl⟩ := mem_image.mp h₀
  exact mem_image.mpr ⟨l,mem_filter.mpr ⟨h,(a.color _ (alive.survives p₀ g₀ v.1 h)).mpr g⟩,rfl⟩

theorem link.key (v : link x y u σ i d e) :
    Level.stamp y (σ i) e = imageKey σ (Level.stamp x i d) := by
  rw [real_key p₁ v.bound,real_key p₀ v.1.1,imageKey,← v.black p₀ p₁ g₀ a]
  exact Prod.ext rfl (v.hub p₀ p₁ g₀ a)

end NR15.Flag.Aux.Ridge

