import FastLDMI.Tier.Rewrite.Active

/-! # Preservation of the staged partition and boundary contacts -/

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

namespace Live
variable (h : Replay.Run z r e B X T v R)
include h


theorem inside_labels (α : Fin k) (u : Store V K) (c : area z α i) :
    (splice e F v α u).m i = center e v α := if_pos ((area_scope z α i).mp c)

theorem outside_labels (α : Fin k) (u : Store V K) (c : ¬area z α i) :
    (splice e F v α u).m i = u.m i := if_neg (mt (area_scope z α i).mpr c)

theorem outside_nodes (g : Marked z e T v α u) (c : ¬area z α i) :
    (splice e F v α u).nodes (u.m i) = u.nodes (u.m i) := by
  have q : u.m i ≠ center e v α := by
    intro f
    have y := inside h α
    rw [← f] at y
    exact c ((next_closed z α (g.internal i)).mp y)
  exact Function.update_of_ne q _ _

theorem marked (g : Marked z e T v α u) : Marked z e T v (α.val+1) (splice e F v α u) := by
  refine ⟨?_,?_,rates_eq h g,rfl⟩
  · intro i
    by_cases y : area z α i
    · rw [inside_labels h _ _ y]
      exact (show (z.stage _).m _ = _ from inside h α).trans
        (show (z.stage _).m _ = _ from y).symm
    rw [outside_labels h _ _ y]
    exact (z.step α).finer (g.internal i)
  intro i j v₀
  have t := scope_closed z α v₀
  by_cases y : area z α i
  · rw [inside_labels h _ _ y,inside_labels h _ _ (t.mp y)]
  have n := mt t.mpr y
  rw [outside_labels h _ _ y,outside_labels h _ _ n]
  exact g.same i j (((z.step α).outside (mt (area_scope ..).mpr y)).1.trans
    (v₀.trans ((z.step α).outside (mt (area_scope ..).mpr n)).1.symm))

theorem boundary_at (g : Marked z e T v α u) (a : area z α i) (b : area z α j) :
    u.B i j = feeAt z e v α (e i) (e j) := by
  rw [g.outer,boundary]
  by_cases p : u.m i = u.m j
  · rw [remainder_between _ _ _ _ p]
    exact (Replay.stage_between z e v α _ _ (by rw [encoded,encoded]; exact g.iff.mp p)).symm
  have n : z.group e α (e i) ≠ z.group e α (e j) := by
    rw [encoded,encoded]; exact mt g.iff.mpr p
  rw [h.first α ((inside_area ..).mpr a) ((inside_area ..).mpr b) n,
    remainder,Matrix.sub_apply,diagonal_out p,sub_zero]; rfl

theorem boundary_end (g : Marked z e T v k u) (i j : V) :
    u.B i j = finish z e v (e i) (e j) := by
  rw [g.outer,boundary]
  by_cases p : u.m i = u.m j
  · rw [remainder_between _ _ _ _ p]
    exact (Replay.last_between z e v _ _ (by rw [encoded,encoded]; exact g.iff.mp p)).symm
  have n : z.group e k (e i) ≠ z.group e k (e j) := by
    rw [encoded,encoded]; exact mt g.iff.mpr p
  rw [h.exterior n,remainder,Matrix.sub_apply,diagonal_out p,sub_zero]; rfl

theorem retained (g : Marked z e T v j₀ u) (d : j₀ ≤ k)
    (w : Sheet P C x M) (y : Sectional.Closed (z.stage j₀).m C)
    (a : ∀ i, C i → x.m i = (z.stage j₀).m i)
    {E₀ : Sq K m} (c : ∀ i j, C i → C j → u.B i j = E₀ (e i) (e j))
    (b : Alt E₀) (l : Respects (-(plan z e T v j₀)) (plan z e T v j₀) E₀) (D : Finset V) :
    Retained C x u (convert (transport z e T v j₀ d) M D) := by
  refine ⟨fun i j t p => by rw [a _ t,a _ p]; exact g.iff,
    convert_block w (grouped h d) y a D,?_,?_,?_,?_⟩
  · intro i j t p n
    rw [g.price]
    exact l (i:=e i) (j:=e j) (by rwa [←c i j t p])
  · intro i j t p
    rw [c _ _ t p,c _ _ p t,b.skew]
  · intro i t
    rw [c _ _ t t,b.diag]
  intro i j t p n b
  rw [a _ t,a _ p] at b
  rw [g.outer,boundary] at n
  exact n (remainder_between _ _ _ _ (g.iff.mpr b))

theorem retained_in (g : Marked z e T v α u) (w : Sheet P (area z α) (F α).item.low M)
    (D : Finset V) :
    Retained (area z α) (F α).item.low u
      (convert (transport z e T v α.val α.isLt.le) M D) := by
  refine retained h g α.isLt.le w (next_closed z α)
    (fun i b => ((z.step α).inside ((area_scope ..).mp b)).1.symm)
    (fun _ _ a b => boundary_at h g a b) ?_ (h.contact α) D
  exact enter_alt _ _ (h.contact_alt α)

theorem retained_out (g : Marked z e T v k u) (w : Sheet P All x M)
    (a : x.m = (z.stage k).m) (D : Finset V) :
    Retained All x u (convert (transport z e T v k le_rfl) M D) := by
  refine retained h g le_rfl w (fun _ _ _ => Iff.rfl)
    (fun i _ => congrFun a i) (fun i j _ _ => boundary_end h g i j) ?_ h.top.2 D
  exact remainder_alt _ (h.contact_alt k)

end Live

end
end FastLDMI.Tier.Rewrite
