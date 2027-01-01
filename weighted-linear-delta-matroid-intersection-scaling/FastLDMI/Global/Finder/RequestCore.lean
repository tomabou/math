import FastLDMI.Global.Finder.Request
import FastLDMI.Pulse.Rule

/-! # Semantics and cost of the stored core and interval outputs -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Finder
open Polar Bundle Arms Arbor
noncomputable section

namespace Heavy
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {k h p i j : V} {s : Slots V} {B : Matrix V V K} {f : V → K}
    {q r : V → ℤ} {a l : ℤ} {n b γ L : ℕ} {v : Axis V}

variable {u : Record V K} {m : Machine V K}

/-- The extra normalization at the blank is applied only to the pivot
source.  This defines the pure core, preceding the physical shear. -/
def baseRow (k p : V) (u : Record V K) (f : V → K) (x : V → K) (i : V) :=
  if i = k then x p / f p else u.vector i ⬝ᵥ x

def offset (m : Machine V K) (z : ℕ → K) (i : V) :=
  (m.bands.map fun w => w.coeff i * z w.key).sum

/-- 'src' is an analysis-only description of source values for argument x.
The circuit is only charged per boundary slot. The J-inputs of each
stage can be retained on separate columns. -/
structure Core (k p : V) (s : Slots V) (f : V → K) (h : V)
    (u : Record V K) (m : Machine V K) (src : (V → K) → ℕ → K) (γ : ℕ) : Prop where
  pivot : p ∈ m.special
  nonzero : f p ≠ 0
  blank : k ∈ m.special
  hub : h ∈ m.special
  outside : ∀ i, s.hub i ≠ h → i ∈ m.special
  width : m.special.length ≤ γ * side s h
  sources : m.bands.length ≤ γ * side s h
  explicit : ∀ x, (m.up x).Ensures
    (fun z => (∀ i ∈ m.special, z.1 i = baseRow k p u f x i) ∧
      (∀ w ∈ m.bands, z.2 w.key = src x w.key)) (γ * side s h)
  depends : ∀ x y : V → K, (∀ i ∈ m.special, y i = x i) →
      (∀ i ∈ m.special, baseRow k p u f y i = baseRow k p u f x i) ∧
      (∀ w ∈ m.bands, src y w.key = src x w.key)
  others : ∀ i, i ∉ m.special → ∀ x : V → K, u.vector i ⬝ᵥ x = x i + offset m (src x) i

end Heavy

end
end FastLDMI.Global.Finder
