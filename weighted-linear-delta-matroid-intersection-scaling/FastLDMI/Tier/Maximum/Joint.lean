import FastLDMI.Tier.Maximum.Branch

/-! # Depth invariance under splices and replay -/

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

theorem step_value (h : Route.Step β x s y) (a : EmptyOn y.bank All) (m : y.m i = y.m j) :
    overlap y i j = if y.m i = s.item.hub then max 0 s.item.len + overlap x i j
      else overlap x i j := by
  cases h with
  | openAt v => exact open_value v a m

theorem step_clean (h : Route.Step β x s y) (a : EmptyOn y.bank All) :
    EmptyOn x.bank All := by
  cases h with
  | openAt v => exact descend_clean v a

def MatchDepth (x : Traverse.State V K) (u : Store V K) :=
  ∀ i j, joint u i j = overlap x i j

theorem splice (p : Replay.Run z r e B X D₀ v R₀) (g : Rewrite.Marked z e D₀ v α u₀)
    (c : EmptyOn (z.stage (α.val+1)).bank All) (a : MatchDepth (z.stage α) u₀) :
    MatchDepth (z.stage (α.val+1)) (Rewrite.splice e F₀ v α u₀) := by
  intro i j
  by_cases w : (z.stage (α.val+1)).m i = (z.stage (α.val+1)).m j
  · rw [joint,if_pos ((Live.marked p g).iff.mpr w),step_value (z.step α) c w]
    by_cases y : area z α i
    · have d : (Rewrite.splice e F₀ v α u₀).nodes (center e v α) =
          Rewrite.node e F₀ v α u₀ := Function.update_self ..
      rw [if_pos (show (z.stage (α.val+1)).m i = _ from y),
        Live.inside_labels p α u₀ y,d,←a i j]
      rfl
    have b := mt (scope_closed z α w).mpr y
    have l := ((z.step α).outside (mt (area_scope ..).mpr y)).1.trans
      (w.trans ((z.step α).outside (mt (area_scope ..).mpr b)).1.symm)
    rw [if_neg (show (z.stage (α.val+1)).m i ≠ _ from y),
      Live.outside_labels p α u₀ y,Live.outside_nodes p g y,←a i j,joint,
      if_pos (g.iff.mpr l)]
  rw [joint,if_neg (mt (Live.marked p g).iff.mp w),overlap,if_neg w]

theorem clean_down (a : EmptyOn (z.stage k).bank All) (l : n ≤ k) :
    EmptyOn (z.stage n).bank All := by
  induction l using Nat.decreasingInduction with
  | self => exact a
  | of_succ i h ih => exact step_clean (z.step ⟨i,h⟩) ih

theorem replay (p : Replay.Run z r e B X D₀ v R₀) (g : Rewrite.Marked z e D₀ v 0 u₀)
    (c : EmptyOn (z.stage k).bank All) (a : MatchDepth (z.stage 0) u₀) (l : n ≤ k) :
    Rewrite.Marked z e D₀ v n (Rewrite.replay e F₀ v u₀ n l) ∧
      MatchDepth (z.stage n) (Rewrite.replay e F₀ v u₀ n l) := by
  induction n with
  | zero => exact ⟨g,a⟩
  | succ j ih =>
    have y := ih (Nat.le_of_succ_le l)
    exact ⟨Live.marked (α:=⟨j,l⟩) p y.1,
      splice (α:=⟨j,l⟩) p y.1 (clean_down c l) y.2⟩

end
end FastLDMI.Tier.Maximum
