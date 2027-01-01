import FastLDMI.Tier.Rewrite.Convert

/-! # Common data for transforming a component at the exposed boundary -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Rewrite
open Polar Arbor Sectional
noncomputable section
variable {V U I K : Type} [DecidableEq V] [Fintype V] [Field K]
  [DecidableEq U] [Fintype U] [DecidableEq I] [Fintype I]
  {C E : V → Prop} {a : U → V} {f : V → K} {l t : ℤ}
  {h i j b : V} {h₀ h₁ h₂ : U} {u : Store V K} {x : Bed V K}
  {P Q P₀ : Book V K} {M N A : Polar.Change V K} {Y Z : Bin V K}
  {o o' p q w : V → ℤ} {L B J : Matrix V V K} {c : V → Twig V K} {y : Twig V K}
  {J₀ : Finset U} {D : Finset V}

variable {S : Selection V K}

open Traverse
variable {d : Axis V} {z : Traverse.State V K} {θ : V → V}
  {H₀ : Matrix V V K} {O : Polar.Change V K}
  {G : Batch.Deck V K}


structure Boundary (S : Selection V K) (C : V → Prop) (P : Book V K)
    (q p : V → ℤ) (M N : Polar.Change V K) (J B : Matrix V V K) (D : Finset V)
    : Prop extends Fits S C P where
  price : ∀ i, C i → p i = flipPrice q D i
  legal : LegalContact C p B
  map : ∀ {U : Type} [Fintype U] [DecidableEq U] {a : U → V}, Span C a →
    block a N = slide (B.submatrix a a) * turn K (pull a D) *
      slide (-(J.submatrix a a)) * block a M * turn K (pull a S.pick)

omit [Field K] in
theorem same_pull (s : Span C a) {D₀ : Finset V}
    (p : ∀ i, C i → (i ∈ D ↔ i ∈ D₀)) : pull a D = pull a D₀ := by
  ext i; simp only [mem_pull,p _ (s.mem i)]

omit [Field K] in
theorem empty_pull (s : Span C a)
    (p : ∀ i, C i → i ∉ D) : pull a D = ∅ := by
  ext i; simp [p _ (s.mem i)]

omit [Field K] in
theorem full_pull (s : Span C a)
    (p : ∀ i, C i → i ∈ D) : pull a D = univ := by
  ext i; simp [p _ (s.mem i)]

theorem one_turn (K : Type) [Field K] :
    turn K (∅ : Finset V) = 1 := by
  ext i j
  change (1 : Polar.Change V K) (Polar.changeAt ∅ i) j = _
  rcases i with i|i <;> simp [Polar.changeAt,one_apply]

namespace Boundary
variable (g : Boundary S C P q p M N J B D)
include g

theorem active (c : C i) (n : i ∈ D) : p i = -q i := by
  rw [g.price i c,flipPrice,if_pos n]

theorem inactive (c : C i) (n : i ∉ D) : p i = q i := by
  rw [g.price i c,flipPrice,if_neg n]

theorem parity (c : C i) : p i % 2 = q i % 2 := by
  rw [g.price i c,flipPrice]; split <;> omega

theorem bill (c : C i) (y : P.mate i ≠ i) : S.bill i =
    if i ∈ S.pick then P.pay i else 0 := by
  simp [Selection.bill,Selection.amount,g.mate _ c,y,g.pay _ c]

end Boundary

end
end FastLDMI.Tier.Rewrite
