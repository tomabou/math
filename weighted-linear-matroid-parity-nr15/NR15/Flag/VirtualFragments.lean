import NR15.Flag.VirtualBands
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Nested.Cut.ReserveSplit.Stretch
open NR53.Postorder.Split NR53.Contacts.Remap
open Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n m i j k l o t d : ℕ}
  {σ : Mem ℕ} {D : Table}
local notation "at₀" => NR53.Postorder.Split.cut


variable {f a : Mem ℕ}
namespace Mapped
variable (v : Mapped n m f)
include v

theorem uniform (u : Runs.Blocks n a D) (b : Mem ℕ)
    (w : ∀ i, i < n → b (f i) = a i) :
    Runs.Blocks m b (divide m (color n D f)) := by
  apply grouped
  intro i j _ _ e h
  obtain ⟨i₀,x,rfl,h₁⟩ := v.inferred h
  obtain ⟨j₀,y,rfl,h₂⟩ := v.inferred (show color n D f j ≠ 0 from e ▸ h)
  obtain ⟨t,p,g,d₁,d₂⟩ := located u x
  obtain ⟨t',p',g',d₁',d₂'⟩ := located u y
  have : t' = t := by omega
  subst t'
  rw [w _ x,w _ y,u.same t p i₀ d₁ d₂,u.same t p j₀ d₁' d₂']

theorem starts (u : Runs.Blocks n a D) (x : i < n)
    (h : newGroup (color n D f) (f i)) :
    (f i ≠ 0 ∧ ¬∃ j < n, f j = f i - 1) ∨
    ∃ t < D.1, f (at₀ D t) = f i := by
  obtain ⟨t,p,w,g,e⟩ := located u x
  rcases eq_or_lt_of_le g with rfl|g
  · exact .inr ⟨t,p,rfl⟩
  have b : f i ≠ 0 := by have := v.asc 0 i (by omega) x; omega
  refine .inl ⟨b,?_⟩
  rintro ⟨j,y,a₀⟩
  have r := v.consecutive y x (by omega)
  have y₀ := point u p (show at₀ D t ≤ j from by omega)
    (show j < at₀ D (t+1) from by omega)
  simp [newGroup,b,← a₀,v.read x,v.read y,w,y₀] at h

theorem limit (u : Runs.Blocks n a D) :
    (divide m (color n D f)).1 ≤ D.1 + 2*(m-n) := by
  let gap := range m \ (range n).image f
  have count : gap.card ≤ m-n := by
    have sub : (range n).image f ⊆ range m := by
      intro i h
      obtain ⟨j,p,rfl⟩ := mem_image.mp h
      exact mem_range.mpr (v.inside j (mem_range.mp p))
    have inj : Set.InjOn f (↑(range n)) :=
      fun _ p _ q e => v.inj (mem_range.mp p) (mem_range.mp q) e
    simp only [gap,card_sdiff_of_subset sub,card_image_of_injOn inj,card_range,le_refl]
  let old := (range D.1).image (fun t => f (at₀ D t))
  let groups := enumerate (newGroup (color n D f)) m
  have y := enumerate_spec (newGroup (color n D f)) m
  have sub : (range groups.1).image groups.2 ⊆ old ∪ gap ∪ gap.image (·+1) := by
    intro k h
    obtain ⟨s,b,rfl⟩ := mem_image.mp h
    obtain ⟨p,g⟩ := y.valid s (mem_range.mp b)
    change groups.2 s < m at p
    change newGroup _ (groups.2 s) at g
    by_cases e : groups.2 s ∈ (range n).image f
    · obtain ⟨i,x,l⟩ := mem_image.mp e
      rw [← l] at p g ⊢
      rcases v.starts u (mem_range.mp x) g with ⟨a₀,h₁⟩|⟨t,w,g₀⟩
      · have o : f i - 1 ∉ (range n).image f := by simpa using h₁
        exact mem_union_right _ (mem_image.mpr ⟨f i-1,
          mem_sdiff.mpr ⟨mem_range.mpr (by omega),o⟩,by omega⟩)
      exact mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨t,mem_range.mpr w,g₀⟩))
    exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨mem_range.mpr p,e⟩))
  have inj : Set.InjOn groups.2 (↑(range groups.1)) :=
    fun i p j q e => y.inject i (mem_range.mp p) j (mem_range.mp q) e
  have h := card_le_card sub
  rw [card_image_of_injOn inj,card_range] at h
  have c : old.card ≤ D.1 := card_image_le.trans_eq (card_range _)
  have o : (gap.image (·+1)).card ≤ gap.card := card_image_le
  change groups.1 ≤ _
  have := card_union_le (old ∪ gap) (gap.image (·+1))
  have := card_union_le old gap
  omega

end Mapped

end NR53.Wedge.Spin.Deferred.Nested.Cut.ReserveSplit.Stretch

