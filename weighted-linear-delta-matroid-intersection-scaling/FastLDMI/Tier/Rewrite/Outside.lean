import FastLDMI.Tier.Rewrite.Enter

/-! # Untouched components and the induction on the chronological array -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Rewrite
open Polar Arbor Sectional
noncomputable section
variable {V U I K : Type} [DecidableEq V] [Fintype V] [Field K]
  [DecidableEq U] [Fintype U] [DecidableEq I] [Fintype I]
  {C E : V → Prop} {a : U → V} {f : V → K} {l t : ℤ}
  {i j b : V} {h₀ h₁ h₂ : U} {u : Store V K} {x : Bed V K}
  {P Q P₀ : Book V K} {M N A : Polar.Change V K} {Y Z : Bin V K}
  {o o' p q w : V → ℤ} {L B J : Matrix V V K} {c : V → Twig V K} {y : Twig V K}
  {J₀ : Finset U} {D : Finset V}

variable {S : Selection V K}

open Traverse Replay MM MM.Schur
variable {m k j₀ : ℕ} {e : V ≃ Fin m} {r : Axis V}
  {F : Stream.Jobs V K k} {α : Fin k} {T : Finset (Fin m)}
  {X : Stream.Square K m k} {R : Rect K k m} {v : Reform.Archive K k m}
  {policy : Policy} {z : Route.Locus policy F} {d : j₀ ≤ k}


theorem retain_old {s : Traverse.Entry V K} {x y : Traverse.State V K}
    (g : Route.Step policy x s y) (n : y.m i ≠ s.item.hub)
    (w : Stored P y.bank (cell y i) (y.m i) y.q M (y.nodes (y.m i))) :
    Stored P x.bank (cell x i) (x.m i) x.q M (x.nodes (x.m i)) := by
  cases g with
  | openAt b => exact b.recover_high n w

theorem keep_eq (z : Route.Locus policy F) (α : Fin k) (n : ¬area z α i) :
    cell (z.stage (α.val+1)) i = cell (z.stage α) i := by
  ext j
  constructor
  · intro w
    have m := mt (scope_closed z α w).mp n
    exact ((z.step α).outside (mt (area_scope ..).mpr m)).1.trans
      (w.trans ((z.step α).outside (mt (area_scope ..).mpr n)).1.symm)
  exact (z.step α).finer

theorem separated (z : Route.Locus policy F) (α : Fin k) (e : V ≃ Fin m)
    (n : ¬area z α i) :
    Trial.Separate (cell (z.stage α) i ∘ e.symm) (inside e F α) := by
  intro j b w
  have r := (area_scope z α (e.symm j)).mpr w
  exact n ((next_closed z α b).mp r)

namespace Live
variable (h : Replay.Run z r e B X T v R)
include h

theorem same_outer (n : ¬area z α i) (M : Polar.Change V K) (D : Finset V) :
    ∀ j l, cell (z.stage α) i (slot j) → cell (z.stage α) i (slot l) →
      convert (transport z e T v (α.val+1) α.isLt) M D j l =
      convert (transport z e T v α.val α.isLt.le) M D j l := by
  apply block_same
  intro U _ _ a s
  have y : Sectional.Closed (z.stage (α.val+1)).m (cell (z.stage α) i) := by
    rw [←keep_eq z α n]; exact Closed.level _ _
  rw [part_block s (grouped h α.isLt) y,part_block s (grouped h α.isLt.le)
    (Closed.level _ _),transport,block_block,transport,block_block,
    h.outside_map α (encode s e) (separated z α e n)]

variable (g : Playback z e T v α.val α.isLt.le S Y u)
include g

theorem untouched (n : ¬area z α i)
    (b : Fits S (cell (z.stage (α.val+1)) i) P)
    (w : Stored P (z.stage (α.val+1)).bank (cell (z.stage (α.val+1)) i)
      ((z.stage (α.val+1)).m i) (z.stage (α.val+1)).q M
      ((z.stage (α.val+1)).nodes ((z.stage (α.val+1)).m i))) :
    Back S (cell (z.stage (α.val+1)) i) P (z.stage (α.val+1)).q Y
      ((splice e F v α u).m i) (splice e F v α u).q
      (convert (transport z e T v (α.val+1) α.isLt) M S.pick)
      ((splice e F v α u).nodes ((splice e F v α u).m i)) := by
  have y := keep_eq z α n
  rw [y] at b
  rw [outside_labels h α u n,outside_nodes h g.toMarked n]
  have a := g.restore i P M b (retain_old (z.step α) n w)
  have m : ∀ j, cell (z.stage α) i j → j ∉ (F α).item.scope :=
    fun _ v => mt (area_scope ..).mpr (mt (next_closed z α v).mp n)
  exact Back.congr a y (fun _ v => ((z.step α).outside (m _ v)).2.1)
    ⟨fun _ v => if_neg (m _ v),same_outer h n _ _⟩

theorem advance :
    Playback z e T v (α.val+1) α.isLt S Y (splice e F v α u) := by
  refine ⟨marked h g.toMarked,fun i _ _ p w => ?_⟩
  by_cases n : area z α i
  · exact entered h g n p w
  exact untouched h g n p w


end Live

end
end FastLDMI.Tier.Rewrite
