import NR15.Flag.CapeJoin
/-! The base in the new chain has the same length as the retained
prefix in the old chain. Positive bases have unique partners. -/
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

variable {z' : Slot y}
theorem prefix_unique (p : Level.Sound n x) (q₀ : root p q) (r₀ : root p r)
    (w : cell p q 0 = cell p r 0) : q = r := by
  have b := (current (Nat.zero_le (pos p q))).1
  have c := (current (Nat.zero_le (pos p r))).1
  rw [w] at b
  have i := home p (cell p r 0)
  have t := b.2.1.trans c.2.1.symm
  exact (branches (c.2.2 i) (b.2.2 i) q₀ t.symm).antisymm (branches (b.2.2 i) (c.2.2 i) r₀ t)

variable (q₀ : root p₀ q) (z₀ : root p₁ z)
    (j₀ : paired p₀ p₁ u σ q z)
include p₀ p₁

theorem paired_one (z₀ : root p₁ z) (z₁ : root p₁ z') (h : paired p₀ p₁ u σ q z)
    (w : paired p₀ p₁ u σ q z') : z = z' :=
  prefix_unique p₁ z₀ z₁ (Lift.one p₀ p₁ h w)

include a g₀

theorem paired_other (q₀ : root p₀ q) (q₁ : root p₀ r) (h : paired p₀ p₁ u σ q z)
    (w : paired p₀ p₁ u σ r z) : q = r :=
  prefix_unique p₀ q₀ q₁ (Lift.other p₀ p₁ g₀ a h w)

theorem from_cut (t : 0 < cut p₀ u q) : ∃ z, root p₁ z ∧ paired p₀ p₁ u σ q z := by
  obtain ⟨r,h⟩ := card_pos.mp t
  obtain ⟨z,v⟩ := relocate p₀ p₁ g₀ a (mem_filter.mp h).2
  obtain ⟨s,⟨b,e⟩,_⟩ := head p₁ z
  exact ⟨s,b,exists_pair p₀ p₁ g₀ a (mem_cone.mp (mem_filter.mp h).1) e v⟩

theorem from_base (t : 0 < base p₀ p₁ u σ z) : ∃ q, root p₀ q ∧ paired p₀ p₁ u σ q z := by
  obtain ⟨r,h⟩ := card_pos.mp t
  obtain ⟨q,v⟩ := (mem_filter.mp h).2
  obtain ⟨s,⟨b,e⟩,_⟩ := head p₀ q
  exact ⟨s,b,exists_pair p₀ p₁ g₀ a e (mem_cone.mp (mem_filter.mp h).1) v⟩

include q₀ z₀ j₀
theorem equal_length : cut p₀ u q = base p₀ p₁ u σ z := by
  let t := (cone p₀ q).filter fun s => kept p₀ u s
  have h (s) (m : s ∈ t) := relocate p₀ p₁ g₀ a (mem_filter.mp m).2
  refine card_bij (fun s m => (h s m).choose) ?_ ?_ ?_
  · intro s m
    have k := (h s m).choose_spec
    exact mem_filter.mpr ⟨mem_cone.mpr ((transferred p₀ p₁ g₀ a q₀ z₀ k j₀).mp
      (mem_cone.mp (mem_filter.mp m).1)),s,k⟩
  · intro s l r b e
    have k := (h s l).choose_spec
    rw [e] at k
    exact k.other p₀ p₁ g₀ a (h r b).choose_spec
  intro z' m
  obtain ⟨b,r,w⟩ := mem_filter.mp m
  have v := (transferred p₀ p₁ g₀ a q₀ z₀ w j₀).mpr (mem_cone.mp b)
  have t : r ∈ t := mem_filter.mpr ⟨mem_cone.mpr v,w.safe⟩
  exact ⟨r,t,(h r t).choose_spec.one p₀ p₁ w⟩

end NR15.Flag.Aux.Ridge

