import NR15.Tier.FoldInterval
/-! Intersecting cells are nested in depth order. A wide child
below the bottom of a stamp run starts a new run immediately. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Fold
open NR53 NR53.Packing NR53.Phys NR53.Phys.Bands NR53.Front Finset NR15.Run
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n d f k l m b : ℕ}
  {x : Cabinet F} {i j a : Fin n}

variable {q r s : Slot x} {p : Level.Sound n x}

theorem resident (p : Level.Sound n x) (w : IndexStack.wide i (Level.cell x d i)) :
    i ∈ Level.cell x d i := by
  obtain ⟨j,_,m,_⟩ := w
  exact ((Level.layers p.own p.order d).tree i ⟨j,m⟩).here

theorem within (p : Level.Sound n x) (a₀ : a ∈ Level.cell x d i)
    (a₁ : a ∈ Level.cell x f j) (l : d ≤ f) :
    Level.cell x f j ⊆ Level.cell x d i :=
  (Level.along p a₀ a₁ l).sub

theorem home (p : Level.Sound n x) (q : Slot x) : hub p q ∈ Body p q :=
  in_body.mpr (resident p (wide le_rfl (depth p q)))

theorem bottom (p : Level.Sound n x) (q : Slot x) : hub p q ∈ Core p q :=
  in_core.mpr (resident p (wide (depth p q) le_rfl))

theorem shrink (p : Level.Sound n x) (q : Slot x) : Core p q ⊆ Body p q := by
  intro i t
  exact in_body.mpr (within p (in_body.mp (home p q)) (in_core.mp (bottom p q))
    (depth p q) (in_core.mp t))

theorem same_slot (m : i ∈ Body p q) (w : i ∈ Body p r)
    (u : top q ≤ top r) (v : top r ≤ bot q) : q = r := by
  have h : i ∈ Level.cell x (top q) (hub p q) := in_body.mp m
  -- A white side branch may diverge above the bottom. Its own wide
  -- support would force a black row not present at the bottom.
  have l : IndexStack.wide (hub p r) (Level.cell x (top r) (hub p r)) :=
    wide le_rfl (depth p r)
  obtain ⟨j,b,c⟩ :=
    Seen.row .self ((Level.layers p.own p.order _).tree _ ⟨i,in_body.mp w⟩) l
  have y := within p h (in_body.mp w) u b
  have y₀ : j ∈ black x (Body p q) := mem_filter.mpr ⟨in_body.mpr y,Level.row_iff.mp c⟩
  rw [← same u v] at y₀
  exact common p u v le_rfl (depth p r)
    (Level.separate (Set.mem_toFinset.mp (mem_filter.mp y₀).1) b)

theorem child_of (m : i ∈ Core p q) (w : i ∈ Level.cell x (bot q+1) (hub p r))
    (a : top r ≤ bot q+1) (b : bot q+1 ≤ bot r) : Child p q r ∧ i ∈ Body p r := by
  have u : top r = bot q+1 := by
    by_contra e
    have y : i ∈ Level.cell x (bot q) (hub p r) := by
      have t : hub p r ∈ Level.cell x (bot q) (hub p r) :=
        resident p (wide (by omega) (by omega))
      have l : hub p r ∈ Level.cell x (bot q+1) (hub p r) :=
        resident p (wide a b)
      exact within p t l (by omega) w
    obtain rfl := common p (depth p q) le_rfl (by omega) (by omega)
      (Level.separate (in_core.mp m) y)
    omega
  refine ⟨⟨u,?_⟩,in_body.mpr (by rwa [u])⟩
  intro j l
  have o := in_body.mp l
  rw [u] at o
  exact in_core.mpr (within p (in_core.mp m) w (by omega) o)

theorem child_exists (m : i ∈ Core p q)
    (w : i ∈ Level.cell x (bot q+1) j)
    (b : IndexStack.wide j (Level.cell x (bot q+1) j)) :
    ∃ r, Child p q r ∧ i ∈ Body p r ∧ hub p r = j := by
  obtain ⟨r,⟨h,a,k⟩,_⟩ := unique p b
  have t := child_of m (h.symm ▸ w) a k
  exact ⟨r,t.1,t.2,h⟩

end NR15.Tier.Fold
