import NR15.Root.Common
import NR53.Transition

/-! Opening a digit at the actual NR53 input. -/
set_option autoImplicit false
namespace NR15.Root
open NR53 Finset Snapshot
variable {F : Type} [Field F] {r p e n : ℕ} {A : Mat F r p}
  {c : Fin p → ℤ} {D : Prices r e} {B J : Selection p} {S T : Selection r}
  {ρ : Fin e → Fin e} {l : List ℕ} {ds : List (Selection p)}

theorem begin_clean (h : Feasible A (markedCost c B) D B S)
    (co : NR53.Coherent D S) (ne : D.Nested)
    (sm : D.live.card+1 ≤ n)
    (a : Rounds A c D B S 1 J T l ds)
    (res : D.Respects T ρ) (simple : (D.fold ρ).Simple T) :
    Clean A c (D.fold ρ) J T ∧
    Cost.High A c (atBasis B S D n) (reduced J T (D.fold ρ)) (markBill B J) l ∧
    (markBill B J).added + (markBill B J).removed = lengths ds := by
  have z := a.settled h
  have t := (z.cut.commit h n).more (clean_up (z.cut.feasible h) n sm res)
  refine ⟨z.cut.fold h co ne z.closed res simple,.init ?_ z.caps,(a.commit h n).2.1⟩
  simpa only [Counts.append,Counts.zero,markBill,add_zero] using t

theorem start_noNeutral (A : Mat F r p) (w : Fin p → ℤ) (D : Prices r e) :
    NoNeutral A w D ∅ univ := by
  intro K t
  have := t.basis.2
  rw [card_univ,Fintype.card_fin] at this
  exact card_eq_zero.mp (by omega)

namespace Digit
open Phase
variable [DecidableEq F] {j : Pass F} {a : Carry F}

theorem opening (ok : Invariant (before j) a) (n : ℕ) :
    let X := initial j a n
    X.valid (physical (after j) a) (charges j a) ∧ X.marks = X.chosen ∧
      NoNeutral (physical (after j) a) (markedCost (charges j a) X.chosen) X.dual X.chosen X.live :=
  ⟨initial_valid ok _,rfl,start_noNeutral _ _ _⟩

end Digit
end NR15.Root
