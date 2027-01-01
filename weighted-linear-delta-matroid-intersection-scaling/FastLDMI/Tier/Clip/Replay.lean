import FastLDMI.Tier.Clip.Bucket
import FastLDMI.Tier.Dues.Replacement

/-! # Every replayed branch satisfies the bidirectional price interval -/

open Matrix Finset LDMI Sum
namespace FastLDMI.Tier
open Polar Arbor Traverse Inventory
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P Q : Book V K} {M N : Polar.Change V K} {Y Z : Bin V K}
  {u : Store V K} {D C : V → Prop} {v : Twig V K} {q : V → ℤ}
  {m n a b k : ℕ} {i j h : V} {l : ℤ} {f : V → K}
  {B : Bed V K} {c : V → Twig V K} {d : Disk V K}
  {x y : Traverse.State V K} {t : Policy} {w : Traverse.View V K}
  {r : Axis V} {s : Traverse.Entry V K} {α β : Fin k}
  {F : Stream.Jobs V K k} {z : Route.Locus t F}


open Rewrite Sectional
variable {θ mate : V → V} {T : Finset (Fin n)} {e : V ≃ Fin n}
  {A : Matrix V V K} {v₀ : Reform.Archive K k n} {j₀ : ℕ}
  {X : Stream.Square K n k} {W : MM.Schur.Rect K k n}

theorem Normal.splice (p : Replay.Run z r e A X T v₀ W) (g : Marked z e T v₀ α u)
    (b : Buckets Y (z.stage α)) (a : Normal m Y All u) :
    Normal m Y All (Rewrite.splice e F v₀ α u) := by
  intro i _
  rw [Normal.cell (Live.marked p g)]
  by_cases y : area z α i
  · rw [fixed_area z α y,Live.inside_labels p α u y]
    have d : (Rewrite.splice e F v₀ α u).nodes (center e v₀ α) = node e F v₀ α u :=
      Function.update_self ..
    rw [d]
    refine .fork (b.free (z.step α) _) ?_ ?_
    · intro _ j _ h
      change u.q j ≤ u.q _ + _
      rw [g.price]
      exact (Dues.transferred p α j h).2
    intro j h
    change Clipped m Y (region (area z α) u.m (u.m j)) (u.m j) (u.nodes (u.m j))
    rw [Normal.child g h]
    exact a j trivial
  rw [keep_eq z α y,Live.outside_labels p α u y,Live.outside_nodes p g y,←Normal.cell g]
  exact a i trivial

theorem Normal.replay (p : Replay.Run z r e A X T v₀ W)
    (g : Marked z e T v₀ 0 u) (b : Buckets Y (z.stage 0))
    (a : Normal m Y All u) (d : j₀ ≤ k) :
    Buckets Y (z.stage j₀) ∧ Marked z e T v₀ j₀ (Rewrite.replay e F v₀ u j₀ d) ∧
      Normal m Y All (Rewrite.replay e F v₀ u j₀ d) := by
  induction j₀ with
  | zero => exact ⟨b,g,a⟩
  | succ j ih =>
    obtain ⟨x,y,z'⟩ := ih (Nat.le_of_succ_le d)
    exact ⟨x.advance (z.step ⟨j,d⟩),Live.marked (α:=⟨j,d⟩) p y,
      z'.splice (α:=⟨j,d⟩) p y x⟩

variable [DecidableEq K]

theorem Proper.rebuild (mate : V → V) (p : Replay.Run z r e A X T v₀ W)
    (q : Choice (z.stage 0) (pull e T) θ) (a : Proper m (z.stage 0)) :
    Normal m (bin r (z.stage 0) θ (incoming e v₀)) All
      (Rewrite.rebuild r mate (z.stage 0) e F v₀ (pull e T) θ) := by
  obtain ⟨_,_,u⟩ := z.valid 0
  have g : Marked z e T v₀ 0 (Rewrite.launch r mate (z.stage 0) e v₀ (pull e T) θ) :=
    ⟨fun i => q.within _ (z.fixed 0 i),fun _ _ y => congrArg θ y,(start_price ..).symm,rfl⟩
  exact (Normal.replay p g (fun _ _ c => Proper.owners r _ u q c)
    (a.launch r mate v₀ e u q) le_rfl).2.2

end
end FastLDMI.Tier
