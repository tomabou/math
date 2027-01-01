import FastLDMI.Tier.Maximum.Joint

/-! # The complete maximum call preserves every joint depth -/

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

open Sectional
variable [DecidableEq K] {θ : V → V} {Y : Bin V K}

theorem rebuild_depth (mate : V → V) (p : Replay.Run z r e B X D₀ v R₀)
    (q : Choice (z.stage 0) (pull e D₀) θ) (a : β.limit = none)
    (h : z.stage k = beginFrom u₀ Y) (c : EmptyOn Y All) :
    Meter.Shift univ u₀ (Rewrite.rebuild r mate (z.stage 0) e F₀ v (pull e D₀) θ) 0 := by
  obtain ⟨_,_,u⟩ := z.valid 0
  let x := z.stage 0
  let y := Rewrite.launch r mate x e v (pull e D₀) θ
  have g : Marked z e D₀ v 0 y :=
    ⟨fun i => q.within _ (z.fixed 0 i),fun _ _ o => congrArg θ o,(start_price ..).symm,rfl⟩
  have b : MatchDepth x y := by
    intro i j
    by_cases w : x.m i = x.m j
    · rw [joint,if_pos (g.iff.mpr w),overlap,if_pos w]
      change Stability.depth i j (leaves mate _ x _ _ (θ (x.m i))) = _
      rw [leaves,show x.m (θ (x.m i)) = x.m i from q.within _ (u.fixed _)]
      cases f : x.nodes (x.m i) with
      | point | pair => rfl
      | fork => exact (z.bottom _ _ _ _ _ ⟨u.fixed i,f,fun _ _ d => by rw [a] at d; contradiction⟩).elim
    rw [joint,if_neg (mt g.iff.mp w),overlap,if_neg w]
  have o : EmptyOn (z.stage k).bank All := by rw [h]; exact c
  intro i _ j _
  have eq := (replay p g o b le_rfl).2 i j
  rw [h] at eq
  rw [add_zero]
  exact eq.le

end
end FastLDMI.Tier.Maximum
