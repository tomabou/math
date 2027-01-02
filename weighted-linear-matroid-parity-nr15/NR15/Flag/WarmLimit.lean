import NR15.Flag.WarmWage
import NR15.Flag.CapePath
import NR15.Flag.EntranceWeight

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
variable {z' : Slot y}
include p₀ p₁ g₀ a v

theorem extra (b : i ∈ Body p₀ q) :
    σ i ∈ Light p₁ z ↔ i ∈ Light p₀ q := by
  have t : σ i ∈ Body p₁ z := by rw [← v.body p₀ p₁ g₀ a];exact mem_image_of_mem _ b
  simp only [Light,mem_filter,t,b,true_and]
  constructor
  · intro h r hr m
    obtain ⟨u,h'⟩ := relocate p₀ p₁ g₀ a (v.child_kept p₀ p₁ g₀ a hr.1)
    have l : lev p₁ z = lev p₁ u := by
      rw [lev,lev,v.width p₀ p₁ g₀ a,h'.width p₀ p₁ g₀ a]
      exact hr.2
    apply h _ ⟨v.child p₀ p₁ g₀ a hr.1 h',l⟩
    rw [← h'.body p₀ p₁ g₀ a]
    exact mem_image_of_mem _ m
  intro h r hr m
  obtain ⟨u,k,h'⟩ := v.child_back p₀ p₁ g₀ a hr.1
  have l : lev p₀ q = lev p₀ u := by
    have l := hr.2
    rw [lev,lev,v.width p₀ p₁ g₀ a,h'.width p₀ p₁ g₀ a] at l
    exact l
  rw [← h'.body p₀ p₁ g₀ a] at m
  obtain ⟨j,g,u'⟩ := mem_image.mp m
  have e := v.inj p₀ p₁ g₀ a (k.sub g) b u'
  exact h u ⟨k,l⟩ (e ▸ g)

theorem charge :
    Bottom.tax p₀ q = Bottom.tax p₁ z := by
  have eq : (NR15.Tier.Fold.black x (Light p₀ q)).image σ = NR15.Tier.Fold.black y (Light p₁ z) := by
    ext j
    constructor
    · intro l
      obtain ⟨i,m,rfl⟩ := mem_image.mp l
      obtain ⟨t,k⟩ := mem_filter.mp m
      have h : i ∈ Body p₀ q := (mem_filter.mp t).1
      exact mem_filter.mpr ⟨(v.extra p₀ p₁ g₀ a h).mpr t,
          (a.color i (v.survives p₀ p₁ g₀ a h)).mp k⟩
    intro l
    obtain ⟨t,k⟩ := mem_filter.mp l
    have e : j ∈ Body p₁ z := (mem_filter.mp t).1
    rw [← v.body p₀ p₁ g₀ a] at e
    obtain ⟨i,m,rfl⟩ := mem_image.mp e
    exact mem_image_of_mem _ (mem_filter.mpr ⟨(v.extra p₀ p₁ g₀ a m).mp t,
        (a.color i (v.survives p₀ p₁ g₀ a m)).mpr k⟩)
  rw [Bottom.tax,Bottom.tax,Bottom.darkSize,Bottom.darkSize,← eq,card_image_iff.mpr]
  exact (v.inj p₀ p₁ g₀ a).mono (fun _ m => (mem_filter.mp (mem_filter.mp m).1).1)

theorem relative (e : r ∈ Bottom.under p₀ q) :
    ∃ z' ∈ Bottom.under p₁ z, Lift p₀ p₁ u σ r z' := by
  obtain ⟨_,s,t⟩ := mem_filter.mp e
  have l : top q ≤ top r := by
    by_contra! h
    have e := same_slot (home p₀ r) t h.le ((depth p₀ q).trans s)
    exact h.ne (congrArg top e)
  have d := belongs p₀ (q:=r) le_rfl (depth p₀ r)
  have k : kept p₀ u r := ⟨(v.safe.1.trans_le l),v.older p₀ p₁ g₀ a t l d.le⟩
  obtain ⟨z',m⟩ := relocate p₀ p₁ g₀ a k
  refine ⟨z',mem_filter.mpr ⟨mem_univ _,?_,?_⟩,m⟩
  · have := (v.linked p₀ p₁ g₀ a t).2
    have := v.length p₀ p₁
    have := m.stop.2
    omega
  rw [m.pin,← v.body p₀ p₁ g₀ a]
  exact mem_image_of_mem _ t

theorem tags : Bottom.limit p₀ q ≤ Bottom.limit p₁ z := by
  choose b t h using fun i l => v.relative p₀ p₁ g₀ a (r:=i) l
  classical
  let f (i : Slot x) := if l : i ∈ Bottom.under p₀ q then b i l else z
  have u₀ (i) (l : i ∈ Bottom.under p₀ q) :
      Lift p₀ p₁ u σ i (f i) := by rw [show f i = b i l from dite_eq_left l];exact h i l
  have e : Set.InjOn f (Bottom.under p₀ q) := by
    intro i t j l g
    exact (u₀ i t).other p₀ p₁ g₀ a (g.symm ▸ u₀ j l)
  have m : (Bottom.under p₀ q).image f ⊆ Bottom.under p₁ z := by
    intro j k
    obtain ⟨i,l,rfl⟩ := mem_image.mp k
    rw [show f i = b i l from dite_eq_left l]
    exact t _ _
  refine le_trans ?_ (sum_le_sum_of_subset (f:=Bottom.tax p₁) m)
  rw [sum_image e]
  exact le_of_eq (sum_congr rfl fun i l => (u₀ i l).charge p₀ p₁ g₀ a)

end Lift
end NR15.Flag.Aux.Ridge
