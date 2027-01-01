import FastLDMI.Tier.Replay.Produce

/-! # The choices allowed at the exposed leaves -/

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

open Traverse
variable {s : Traverse.State V K} {θ : V → V}

def folded : Twig V K → Prop
  | .fork .. => True
  | _ => False

/-- Singletons can be consumed, pairs are flipped in their entirety, and folded
branches choose either the original centre or a centre and one arm. -/
structure Choice (s : Traverse.State V K) (D : Finset V) (θ : V → V) : Prop where
  within : ∀ h, s.m h = h → s.m (θ h) = h
  keep : ∀ h, s.m h = h → ¬folded (s.nodes h) → θ h = h
  leaf : ∀ h L J, s.m h = h → s.nodes h = .pair L J →
    ∀ i, s.m i = h → (i ∈ D ↔ h ∈ D)
  hub : ∀ h, s.m h = h → folded (s.nodes h) →
    ∀ i, s.m i = h → (i ∈ D ↔ i ∈ pattern (θ h) h)

def physical (s : Traverse.State V K) (D : Finset V) : Finset V := by
  classical
  exact D.filter fun i => ¬folded (s.nodes (s.m i))

def frontier (s : Traverse.State V K) : Finset V := by
  classical
  exact univ.filter fun h => s.m h = h ∧ folded (s.nodes h)

omit [Fintype V] [DecidableEq V] [Field K] in
@[simp] theorem mem_physical (s : Traverse.State V K) (D : Finset V) (i : V) :
    i ∈ physical s D ↔ i ∈ D ∧ ¬folded (s.nodes (s.m i)) := by
  classical
  simp [physical]

omit [Field K] in
@[simp] theorem mem_frontier (s : Traverse.State V K) (i : V) :
    i ∈ frontier s ↔ s.m i = i ∧ folded (s.nodes i) := by
  classical
  simp [frontier]

end
end FastLDMI.Tier.Rewrite
