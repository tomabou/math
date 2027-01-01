import FastLDMI.DTree.Rapid.Node
import FastLDMI.DTree.Payment

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

open Arms.Dag MM Online Slots
namespace Rapid
variable {R : Type} [Fintype R] [DecidableEq R]
    {p : Online.Layout g T R} {d w : Finset I} {j : I} {l l₁ l₂ : List I}
    {g₀ : Kernels} {ε S T' C D U : ℝ} {m n k : ℕ}
    {c : Slots.Chart g T K R} {r r₁ r₂ : Replies g K}
    {post : Post g K} {fee : Fee g K} {ask : Children g K}
    {Z Z₁ Z₂ : LDMI.Mat (Slots T I R) K}

variable [DecidableEq K] {W : Window (Slots T I R) K} {s : Finset (Slots T I R)}

open Arms.Finish
variable {A : LDMI.Mat (Slots T I R) K} {z : Heads g} {ψ : R → V} {H : ℝ}

/-! # The dense inner processor for arbitrary labeled branch trees -/

def dense (K : Type) [Field K] [DecidableEq K] (g₀ : Kernels) : Processor K :=
  fun v u => Rapid.node v u g₀

theorem engine {N : ℕ} (real : MM.Realizes g₀ ε S T' C D)
    (sc : Density C D ε (6*(N+1)) U) :
    Engine K (dense K g₀) N 0 (boosted (6*(N+1)) U) := by
  have x : Quote C D ε (6*(N+1)) U (boosted (6*(N+1)) U) := ⟨sc,le_rfl⟩
  refine ⟨x.large,?_⟩
  intro V I _ _ _ _ g a E F B w post fee ask q v u h
  exact Rapid.node_ok real (x.smaller real (Nat.mul_le_mul_left 6 (Nat.succ_le_succ q))) v u h

open Tier Arbor Tier.Traverse Tier.Stream Tier.Service

theorem picker {N : ℕ} (real : MM.Realizes g₀ ε S T' C D)
    (sc : Density C D ε (6*(N+1)) U)
    (a₀ : Axis T) (b₀ : Axis I) (r : Axis (Axes T I)) (n : r.len ≤ N) (policy : Policy) :
    Root.Proves (Root.pick T I (dense K g₀)) a₀ b₀ r policy
      (Root.tariff (boosted (6*(N+1)) U) 0 r.len) :=
  Root.pick_ok (engine real sc) a₀ b₀ r n policy

end Rapid

end
end FastLDMI.DTree
