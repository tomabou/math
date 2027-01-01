import FastLDMI.Tier.Maximum.PickProof

/-! # Charge-free invariance of the original branch lengths -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Maximum
open Polar Polar.Bundle Arbor DTree DTree.Root DTree.Online MM Arms.Dag
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {E : Matrix T T K} {F : Matrix T V K} {B : Matrix V V K}

variable {n N d M γ k m ℓ H₀ W : ℕ} {u : DTree.Registry g}
    {ε S T' C D R : ℝ} {g₀ : Kernels}



open Traverse Rewrite Stability
variable {x y : Traverse.State V K} {a₀ : V} {v₀ : V → K} {t₀ : V → Twig V K}
    {i j : V} {l : ℤ} {s : Traverse.Entry V K}
    {β : Policy} {V₀ : Traverse.View V K} {b₀ : Bed V K}
    {r : Axis V} {e : V ≃ Fin m} {F₀ : Stream.Jobs V K k} {α : Fin k}
    {X : Stream.Square K m k} {R₀ : MM.Schur.Rect K k m} {v : Reform.Archive K k m}
    {D₀ : Finset (Fin m)} {z : Route.Locus β F₀} {u₀ : Store V K}

def overlap (x : Traverse.State V K) (i j : V) :=
  if x.m i = x.m j then Stability.depth i j (x.nodes (x.m i)) else 0

theorem descend_clean (h : Opened β x n d a₀ l V₀)
    (a : EmptyOn x.bank All) :
    EmptyOn (descend x a₀ l V₀).bank All := by
  have z := h.fixed
  cases h.disk with
  | ordinary tag =>
    intro i _
    by_cases b : x.m i = a₀
    · exact ((restored x a₀ x.bank _ b).1).trans (a _ trivial)
    exact ((retained x a₀ x.bank _ b).1).trans (a _ trivial)
  | packet _ mark => exact absurd ((a _ trivial).symm.trans (mark _ z)) (by simp)

theorem direct_value (h : Opened β x n d a₀ l (Traverse.direct x.bank a₀ v₀ b₀ t₀))
    (tag : x.nodes a₀ = .fork l v₀ b₀ t₀) (m : x.m i = x.m j) :
    let y := descend x a₀ l (Traverse.direct x.bank a₀ v₀ b₀ t₀)
    overlap x i j = if x.m i = a₀ then max 0 l + overlap y i j else overlap y i j := by
  intro y
  rw [overlap,if_pos m]
  by_cases p : x.m i = a₀
  · have s : y.nodes (b₀.m i) = t₀ (b₀.m i) := if_pos (h.sub p)
    rw [if_pos p,p,tag,Stability.depth,overlap,
      show y.m i = b₀.m i from new_m p,show y.m j = b₀.m j from new_m (m.symm.trans p),s]
  have s : y.nodes (x.m i) = x.nodes (x.m i) := if_neg (by rw [h.valid.fixed];exact p)
  rw [if_neg p,overlap,show y.m i = x.m i from old_m p,
    show y.m j = x.m j from old_m (fun q => p (m.trans q)),s,if_pos m]

theorem open_value (h : Opened β x n d a₀ l V₀) (a : EmptyOn x.bank All)
    (m : x.m i = x.m j) :
    let y := descend x a₀ l V₀
    overlap x i j = if x.m i = a₀ then max 0 l + overlap y i j else overlap y i j := by
  generalize e : V₀ = v at *
  cases h.disk with
  | ordinary tag => exact direct_value h tag m
  | packet _ mark => exact absurd ((a _ trivial).symm.trans (mark _ h.fixed)) (by simp)

end
end FastLDMI.Tier.Maximum
