import FastLDMI.Tier.Install.Room

/-! # A renewed file cannot cover an already exposed fork -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Install
open Polar Arbor Pulse Rewrite Traverse Sectional MM MM.Schur
noncomputable section
variable {V I K : Type} [DecidableEq V] [Fintype V] [Field K]
  {m n k : ℕ} {r : Axis V} {e : V ≃ Fin m} {i j h : V}
  {M B J L : Matrix V V K} {P : Book V K} {U : Store V K}
  {x : Traverse.State V K} {D : Finset V} {T : Finset (Fin m)} {θ : V → V}
  {F : Stream.Jobs V K k} {v : Reform.Archive K k m} {α : Fin k}
  {Y : Bin V K} {b : Bed V K} {c : V → Twig V K}

variable {P₀ : Book V K} {O : Polar.Change V K} {l t : ℤ}
  {policy : Policy} {z : Route.Locus policy F} {X : Stream.Square K m k}
  {a b₀ : ℕ} {R : Rect K k m} {u u₀ : Store V K}
  {j₀ : ℕ} {d : j₀ ≤ k} {y : Traverse.State V K} {w : Traverse.Entry V K}
  {s : V → K}


def Bottom (z : Route.Locus policy F) (Y : Bin V K) :=
  ∀ i j, Y.owner i = some j → (z.stage 0).m i = (z.stage 0).m j

theorem low (h : Bottom z Y) (b : j₀ ≤ k) (a : Y.owner i = some j) :
    (z.stage j₀).m i = (z.stage j₀).m j := by
  induction j₀ with
  | zero => exact h i j a
  | succ j ih => exact (z.step ⟨j,b⟩).finer (ih (Nat.le_of_succ_le b))

theorem unpinned (h : Bottom z Y) (α : Fin k) (i : V) :
    ¬Pinned Y (area z α) i := by
  intro b
  obtain ⟨j,l,p,q,y⟩ := split_step (z.step α)
  exact y ((low h α.isLt.le (b j p)).trans (low h α.isLt.le (b l q)).symm)

theorem depth (p : Route.Step policy x w y) (i : V) :
    x.depth i = if y.m i = w.item.hub then y.depth i+w.item.len else y.depth i := by
  cases p; rfl

theorem shallow (z : Route.Locus policy F) (α : Fin k) (n : ¬area z α i) :
    (z.stage α).depth i = (z.stage (α.val+1)).depth i :=
  (depth (z.step α) _).trans (if_neg n)

theorem deep (z : Route.Locus policy F) (α : Fin k) (a : area z α i) (b : area z α j) :
    (z.stage α).depth j = (z.stage (α.val+1)).depth i + (F α).item.len := by
  obtain ⟨_,_,y⟩ := z.valid (α.val+1)
  change (z.stage (α.val+1)).m j = (F α).item.hub at b
  rw [depth (z.step α),if_pos b,y.equal j i
    ((show (z.stage _).m j = _ from b).trans (show (z.stage _).m i = _ from a).symm)]

theorem part_eq (g : Marked z e T v α u) (b : area z α j) :
    region (area z α) u.m (u.m j) = Rewrite.cell (z.stage α) j := by
  ext i
  refine ⟨fun y => g.iff.mp y.2,fun y => ⟨(next_closed z α y).mpr b,g.iff.mpr y⟩⟩

theorem up (y : Replay.Run z r e B X T v R) (g : Marked z e T v α u)
    (h : Bottom z Y) (l : Horizon z Y t α u) :
    Horizon z Y t (α.val+1) (splice e F v α u) := by
  intro i
  by_cases a : area z α i
  · rw [fixed_area z α a,Live.inside_labels y α u a,
      show (splice e F v α u).nodes (center e v α) =
        node e F v α u from Function.update_self ..,node,Guard,if_neg (unpinned h α _)]
    intro j b
    rw [part_eq g b,←sub_add_eq_sub_sub,←deep z α a b]
    exact l j
  rw [keep_eq z α a,Live.outside_labels y α u a,Live.outside_nodes y g a,←shallow z α a]
  exact l i


end
end FastLDMI.Tier.Install
