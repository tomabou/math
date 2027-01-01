import FastLDMI.Audit.Signed.Motion
import FastLDMI.Numeric.Entry.Initial
import FastLDMI.Numeric.Entry.Prices
import FastLDMI.Numeric.Entry.Layout

/-!
# Old prices and fee differences at a digit boundary

The two temporary old coordinates cost at most twice their individual
bound in absolute value. Adding the correction cancels the old first
coordinate, so the returned bound contains just *one* copy of the old
price bound. Neither the support nor the orientation must satisfy any
optimization property for these estimates.
-/

open LDMI Finset Sum
namespace FastLDMI.Audit.Signed
open Numeric Numeric.Entry

variable {T V V' I K : Type} {A B C : ℤ}
    {p : Axes T I → ℤ} {c : I → ℤ}

theorem rename {S : Initial T V I K} (e : V' ≃ T) (u : Box S.prices B) :
    Box (S.rename e).prices B := fun x => u (Initial.relabel e x)

theorem canopy [DecidableEq V] {x : Canopy V I K}
    (a : 0 ≤ A) (p : Box x.q B)
    (g : ∀ i, (extent x.tree i:ℤ) ≤ A) : Box x.prices (A+B) := by
  rintro ((i|i)|i)
  · exact (p (inl i)).trans (le_add_of_nonneg_left a)
  · change |(extent x.tree i:ℤ) - x.q (inl i)| ≤ _
    have h := abs_le.mp (p (inl i))
    have y := g i
    exact abs_le.mpr (by constructor <;> omega)
  exact (p (inr i)).trans (le_add_of_nonneg_left a)

theorem stored (s : Box p B) : Box (storagePrice p) B := by
  rintro ((i|i)|(i|i))
  · exact s i
  · rw [storagePrice,abs_neg];exact s i
  · exact s _
  rw [storagePrice,abs_neg];exact s _

variable [DecidableEq I]

theorem moved (w : Finset I) (s : Box p B) : Box (transferPrice w p) B :=
  fun x => stored s (locate w x)

theorem combined (w : Finset I) (s : Box p B) :
    Box (pairSum (transferPrice w p)) (2*B) := by
  intro i
  rw [pairSum,two_mul]
  exact (abs_add_le _ _).trans (add_le_add (moved w s _) (moved w s _))

theorem difference_box (w : Finset I) (s : Box p B) (f : Box c C) :
    Box (difference w p c) (C+2*B) := by
  intro i
  rw [difference]
  exact (abs_sub _ _).trans (add_le_add (f i) (combined w s i))

theorem restore_box (w : Finset I) (s : Box p B) (f : Box c C) (k : 0 ≤ C) :
    Box (restored w p c) (C+B) := by
  have m := moved w s
  rintro (_|(i|_))
  · simp only [restored,increment,add_zero]
    exact (m _).trans (le_add_of_nonneg_left k)
  · rw [restored,increment,difference,pairSum]
    have t := abs_le.mp (m (inr (inr i)))
    have r := abs_le.mp (f i)
    exact abs_le.mpr (by constructor <;> omega)
  simp only [restored,increment,add_zero]
  exact (m _).trans (le_add_of_nonneg_left k)

end FastLDMI.Audit.Signed
