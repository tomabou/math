import FastLDMI.Tier.Rewrite.Fan

/-! # Reconstructing the one component that closes at the current step -/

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


theorem inside_eq (z : Route.Locus policy F) (α : Fin k) (t : area z α i) :
    region (area z α) (F α).item.low.m ((F α).item.low.m i) = cell (z.stage α) i := by
  have w := (z.step α).inside ((area_scope ..).mp t)
  ext j
  constructor
  · intro a
    have v := (z.step α).inside ((area_scope ..).mp a.1)
    exact v.1.trans (a.2.trans w.1.symm)
  intro a
  have v := (next_closed z α a).mpr t
  exact ⟨v,((z.step α).inside ((area_scope ..).mp v)).1.symm.trans
    ((show (z.stage α).m j = (z.stage α).m i from a).trans w.1)⟩

theorem fixed_area (z : Route.Locus policy F) (α : Fin k) (t : area z α i) :
    cell (z.stage (α.val+1)) i = area z α := by
  unfold area cell
  rw [show (z.stage (α.val+1)).m i = (F α).item.hub from t]

namespace Live
variable (h : Replay.Run z r e B X T v R)
  (g : Playback z e T v α.val α.isLt.le S Y u)
include g

theorem child (b : Origin e (z.stage α) (z.stage (α.val+1)) (F α) P M Q A f p)
    (j : Fits S (area z α) P) (a : area z α i) :
    Back S (region (area z α) (F α).item.low.m ((F α).item.low.m i)) Q (F α).item.low.q
      Y (u.m i) u.q (convert (transport z e T v α.val α.isLt.le) A S.pick)
      (u.nodes (u.m i)) := by
  have t : ∀ j, cell (z.stage α) i j → area z α j :=
    fun _ y => (next_closed z α y).mpr a
  have c := g.restore i Q A ((j.congr b.mate b.pay).sub t) (b.children i a)
  exact Back.congr c (inside_eq z α a)
    (fun i n => ((z.step α).inside ((area_scope ..).mp (t _ n))).2)
    ⟨fun _ _ => rfl,fun _ _ _ _ => rfl⟩

include h

theorem remake (b : Origin e (z.stage α) (z.stage (α.val+1)) (F α) P M Q A f p)
    (j : Fits S (area z α) P) :
    Back S (area z α) P (z.stage (α.val+1)).q Y (center e v α)
      (splice e F v α u).q (convert (transport z e T v (α.val+1) α.isLt) M S.pick)
      (node e F v α u) := by
  have r := retained_in h g.toMarked b.sheet S.pick
  obtain ⟨o,a⟩ := r.arrayed b.sheet (fun _ c => child g b j c)
  exact b.toBase.lift j a (next h g.toMarked b S.pick) r
    (fun s => part_block s (grouped h α.isLt) (scope_closed ..) _ _)

theorem entered (a : area z α i)
    (b : Fits S (cell (z.stage (α.val+1)) i) P)
    (w : Stored P (z.stage (α.val+1)).bank (cell (z.stage (α.val+1)) i)
      ((z.stage (α.val+1)).m i) (z.stage (α.val+1)).q M
      ((z.stage (α.val+1)).nodes ((z.stage (α.val+1)).m i))) :
    Back S (cell (z.stage (α.val+1)) i) P (z.stage (α.val+1)).q Y
      ((splice e F v α u).m i) (splice e F v α u).q
      (convert (transport z e T v (α.val+1) α.isLt) M S.pick)
      ((splice e F v α u).nodes ((splice e F v α u).m i)) := by
  rw [fixed_area z α a] at b w ⊢
  rw [show (z.stage (α.val+1)).m i = (F α).item.hub from a] at w
  obtain ⟨Q,A,f,p,t⟩ := Origin.load e (z.step α) w
  rw [inside_labels h α u a,show (splice e F v α u).nodes (center e v α) =
    node e F v α u from Function.update_self ..]
  exact remake h g t b


end Live

end
end FastLDMI.Tier.Rewrite
