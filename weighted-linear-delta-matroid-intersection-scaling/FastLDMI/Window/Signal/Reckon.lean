import FastLDMI.Window.Transit.Interval

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open DTree Arms.Dag MM Blocking.Emit Star Scan
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {κ : ℕ}
  {i j : V} {l : List V} {n k m : ℕ} {q : V → ℤ} {c : ℤ}
  {s t : State V K} {D : Data V K} {M : Model D} {p : Keys V}
  {a : Option V} {P R : Finset V} {e : Bank V K}
variable {Q : Agenda V} {d : Desk V K} {A B : ℕ}
variable {E : Data V K} {F : Roster V K} {r : V → V} {z : Trace V}
  {f : V → K} {g : V → ℕ} {T : V → Finset V}
variable [DecidableEq K] {C : Clerk V K} {u : Marks V}
variable {y y₁ : Notebook V K}
variable {h : V} {o : Option (Option V)}
variable {w : V → Record V} {keep : V → Bool} {b₀ : Record V}

namespace Bound
open Cost
variable {X : Sheet V K} {E₁ : Data V K} {z₁ : Trace V} {w₁ : V → Record V} {q₁ : V → ℤ}

variable (a₀ : Before C z E D g w) (x₀ : Checkpoint C z E M q c p κ s t y w g keep X)
  (a₁ : After D t X g m q E₁ z₁ w₁ q₁)

include a₀ x₀ a₁

theorem displaced_charge : (displaced C z E s).card + (solid E z).card ≤
    (expired C z).card + (solid E₁ z₁).card := by
  obtain ⟨_,_,_,x⟩ := x₀.prior
  have h : displaced C z E s ⊆ expired C z ∪ (solid E₁ z₁ \ solid E z) := by
    intro i m
    obtain ⟨k,l⟩ := mem_sdiff.mp m
    have y := on.mp k
    by_cases v : C.burst i = true
    · exact mem_union_left _ (mem_filter.mpr ⟨k,v⟩)
    have h : E.hub i = i ∧ s.mode i = .full :=
      Classical.byContradiction fun a => l (mem_fixed.mpr ⟨y,Bool.eq_false_iff.mpr v,a⟩)
    refine mem_union_right _ (mem_sdiff.mpr ⟨?_,mt mem_solid.mp
      (not_solid x.book.ordered y h.1)⟩)
    exact a₁.changed x₀.closed _ (x₀.final.full x.clean.valid h.2)
      (by rw [x.book.opens.source,a₀.source _ y])
  have f := (card_le_card h).trans ((card_union_le ..).trans
    (le_refl _))
  have l := card_sdiff_add_card_eq_card (solid_mono a₀ x₀ a₁)
  omega


omit a₀ in
theorem extra : (live z₁ \ live z).card ≤ (fresh C z E s t).card := by
  have r : live z₁ = confirmed t := by ext i;rw [key,on,a₁.active x₀.closed]
  rw [r]
  exact card_le_card (sdiff_subset_sdiff (Subset.refl _) (filter_subset _ _))

omit a₀ in
theorem remove : (live z \ live z₁).card ≤ (displaced C z E s).card := by
  have r : live z₁ = confirmed t := by ext i;rw [key,on,a₁.active x₀.closed]
  rw [r]
  exact card_le_card (sdiff_subset_sdiff (Subset.refl _) (subset x₀))

theorem reckon :
    (live z₁ \ live z).card + (live z \ live z₁).card + (solid E₁ z₁ \ solid E z).card +
      tickets E₁ z₁ ≤ tickets E z + 11*(expired C z).card + 2*growth E D := by
  have e := extra x₀ a₁
  have d := remove x₀ a₁
  have h := displaced_charge a₀ x₀ a₁
  have k := count x₀ a₁
  have l := reduction x₀ a₁
  have t₀ := card_sdiff_add_card_eq_card (solid_mono a₀ x₀ a₁)
  have n := card_le_univ (live z₁)
  have y := card_le_univ (solid E₁ z₁)
  simp only [tickets]
  omega

end Bound

end
end FastLDMI.Gliding
