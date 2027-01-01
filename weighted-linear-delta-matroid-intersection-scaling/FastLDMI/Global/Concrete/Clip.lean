import FastLDMI.Atlas.Open

/-! # The square cap can be replaced by the given address extent -/

open LDMI Matrix Finset
namespace FastLDMI.Atlas
open Polar Arbor Unroll Isle
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
  {M a : ℕ}
open Stash Small Motion Stability Tower Pulse Rise Crest

/-- The cap is clipped to the physical extent before use. A copy of
the extent itself gives exactly the same control routine and clock. -/
theorem clip (h : a ≤ M^2) : Parcel.choose M a (M^2) = Parcel.choose M a a := by
  simp only [Parcel.choose,Pulse.low,min_eq_left h,min_self]

theorem lower_cap (T : MM.Seed) (v : Axis V) (E : Finset V)
    (q : V → ℤ) (r : List (Event V K)) (X : Ink V K) (h : a ≤ M^2) :
    lower T v E M a q r X = batch v E (Ridge.execute T v v E M a a false r q) X := by
  unfold lower Ridge.execute Spool.run Parcel.add
  simp only [clip h]

theorem settle_cap (T : MM.Seed) (v : Axis V) (C : Finset V)
    (q : V → ℤ) (r : List (Current.Entry V K)) (X : Ink V K) (h : a ≤ M^2) :
    settle T v C M a q r X = batch v C (Current.run T v v C M a a true q r) X := by
  unfold settle Current.run Current.march Current.step Current.route
    Current.full Current.finish Current.flush Ridge.execute Spool.run Parcel.add
  simp only [clip h]

end
end FastLDMI.Atlas
