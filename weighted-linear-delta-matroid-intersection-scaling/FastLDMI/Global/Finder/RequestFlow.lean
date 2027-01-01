import FastLDMI.Global.Finder.RequestIssue

/-! # The local inequalities on actual selected labels at a marked layer -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Finder
open Polar Bundle Arms Arbor
noncomputable section

namespace Heavy
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {k h p i j : V} {s : Slots V} {B : Matrix V V K} {f : V → K}
    {q r : V → ℤ} {a l : ℤ} {n b γ L : ℕ} {v : Axis V}

/-- A real support may come from a second, weighted ordering. Its marked
response is tested in the coordinates of the first (persistent) family.
The hit label j is maximal for the chosen test. -/
structure Flow (k : V) (s : Slots V) (B : Matrix V V K) (f : V → K)
    (h : V) (q : V → ℤ) (a : ℤ)
    (u : Record V K) (m : Machine V K) : Prop where
  before : ∀ i, i ∉ m.special → ∀ j, j ≠ k →
    ∀ d, s.Allowed d → ∀ x, s.Success B f d x → ¬u.higher j x → x ⬝ᵥ u.vector j ≠ 0 →
    ∀ y ∈ d, s.hub y = h →
    s.height i < s.height y → m.height i < m.height j
  cover : ∀ i, i ∉ m.special → ∀ j, j ≠ k →
    ∀ d, s.Allowed d → ∀ x, s.Success B f d x → ¬u.higher j x → x ⬝ᵥ u.vector j ≠ 0 →
    ∀ y ∈ d, s.hub y = h →
    ∀ L, affected m s q L i → d.card - 1 < L →
      (L = 1 ∧ (q i = q h ∨ q i = a)) ∨
      (s.height y ≤ s.height i ∧ m.height i < m.height j)

def Witness (s : Slots V) (B : Matrix V V K) (f : V → K) (q : V → ℤ)
    (u : Record V K) (m : Machine V K) (j : V) (d : Finset V) :=
  s.Allowed d ∧ ∃ x, s.Success B f d x ∧ ¬u.higher j x ∧ x ⬝ᵥ u.vector j ≠ 0 ∧
    ∀ i, x i ≠ 0 → q i = m.price j

/-- FO4 for a single selected label, whose two-probe kernel hits one
price.  This part follows already from the local correctness certificate. -/
def Singleton (k : V) (s : Slots V) (h : V) (q : V → ℤ) (a : ℤ)
    (u : Record V K) (m : Machine V K) :=
  ∀ j, j ≠ k → ∀ y, u.pick j = {y} → s.hub y = h →
    (a = q h ∧ m.price j = q y) ∨ (a = q y ∧ m.price j = q h)

def Solves (w : Solver V K) (γ : ℕ) :=
  ∀ (v : Axis V) (k : V) {s B f h q a}, Problem s B f h q a →
    (w v k s B f h q a).Ensures
      (fun m => ∃ u, Issued k s B f h q a u m γ ∧ Flow k s B f h q a u m)
      (γ * Fintype.card V * side s h)

end Heavy

end
end FastLDMI.Global.Finder
