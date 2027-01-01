import FastLDMI.Window.Bound.Solid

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

def expired (C : Clerk V K) (z : Trace V) := (live z).filter fun i => C.burst i

omit [DecidableEq K] [DecidableEq V] in
theorem expired_le (C : Clerk V K) (z : Trace V) : (expired C z).card ≤ spent C z := by
  have x := sum_le_sum (s := expired C z) (f := fun _ => 1) (g := weightOf C z)
    fun i m => spent_on (on.mp (mem_filter.mp m).1) (mem_filter.mp m).2
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at x
  exact x.trans (sum_le_sum_of_subset (subset_univ _))

include x₀

theorem visible : fixed C z E s ⊆ confirmed s :=
  fun _ h => key.mpr (carry x₀ h).2.1

theorem subset : fixed C z E s ⊆ confirmed t :=
  fun _ h => key.mpr (x₀.final.persists.grow (carry x₀ h).2.1)

theorem lost_le : (lost z t).card ≤ (displaced C z E s).card :=
  card_le_card (sdiff_subset_sdiff (Subset.refl _) (subset x₀))

theorem fresh_le : size t - size s ≤ (fresh C z E s t).card := by
  rw [fresh,card_sdiff_of_subset (subset x₀)]
  exact Nat.sub_le_sub_left (card_le_card (visible x₀)) _

theorem inserts_le : (Relay.added t).card ≤ (fresh C z E s t).card := by
  classical
  apply card_le_card
  intro i m
  have e : extra t (some i) := (mem_filter.mp m).2
  exact mem_sdiff.mpr ⟨key.mpr (inserted x₀.closed e).2.1,
    fun h => (carry x₀ h).1.unchanged e⟩

include a₁

theorem count : (fresh C z E s t).card + (live z).card =
    (live z₁).card + (displaced C z E s).card := by
  have r : confirmed t = live z₁ := by ext i;rw [key,on,a₁.active x₀.closed]
  have y := card_sdiff_add_card_eq_card (subset x₀)
  rw [r] at y
  have h := card_sdiff_add_card_eq_card (show fixed C z E s ⊆ live z from filter_subset _ _)
  rw [fresh,r,displaced]
  omega

include a₀

theorem bill : (displaced C z E s).card + (solid E z).card ≤
    spent C z + (solid E₁ z₁).card := by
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
    (Nat.add_le_add_right (expired_le C z) _))
  have l := card_sdiff_add_card_eq_card (solid_mono a₀ x₀ a₁)
  omega

end Bound

end
end FastLDMI.Gliding
