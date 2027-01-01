import FastLDMI.Tier.Rewrite.Stable

/-! # The exact transformation at the new representative -/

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

variable (g : Marked z e T v α u)
  (b₀ : Origin e (z.stage α) (z.stage (α.val+1)) (F α) P M Q A f p)
include g b₀


theorem lower_parity (c : area z α i) :
    u.q i % 2 = (F α).item.low.q i % 2 := by
  rw [g.price,parity h α.isLt.le,((z.step α).inside ((area_scope ..).mp c)).2]

theorem path (s : Span (area z α) a)
    (j : a h₀ = center e v α) (b : a h₁ = (F α).item.hub) :
    Along (u.q ∘ a) h₀ (p ∘ a) h₁ (F α).item.len
      (block a (transport z e T v (α.val+1) α.isLt)) := by
  have y := h.component_path ((area_scope z α).index s e)
    (h₀:=h₁) (h₁:=h₀) (by simp [b]) (by simp [j,center])
  have t : oldPrice e F α ∘ (e ∘ a) = p ∘ a := funext fun i =>
    b₀.lower (z.step α) (s.mem i)
  rw [t] at y
  rw [transport,block_block,g.price]
  exact y

theorem equation (D : Finset V) (s : Span (area z α) a)
    (j : a h₀ = center e v α) :
    block a (convert (transport z e T v (α.val+1) α.isLt) M D) =
      fuse h₀ (row e v α ∘ a) (u.B.submatrix a a) *
        block a (convert (transport z e T v α.val α.isLt.le) A D) := by
  rw [part_block s (grouped h α.isLt) (scope_closed ..),
    part_block s (grouped h α.isLt.le) (next_closed ..),transport,block_block,
    transport,block_block,b₀.coord s]
  have w : u.B.submatrix a a = (feeAt z e v α).submatrix (e ∘ a) (e ∘ a) :=
    Matrix.ext fun i j => boundary_at h g (s.mem i) (s.mem j)
  rw [w,←Matrix.mul_assoc,h.component_map ((area_scope z α).index s e) (h₁:=h₀)
    (by simp [j,center])]
  simp only [Matrix.mul_assoc,row,Function.comp_assoc]

theorem next (D : Finset V) :
    Next (area z α) (F α).item.hub (center e v α) p (splice e F v α u).q
      (F α).item.len (row e v α) (transport z e T v (α.val+1) α.isLt) u
      (convert (transport z e T v (α.val+1) α.isLt) M D)
      (convert (transport z e T v α.val α.isLt.le) A D) := by
  refine ⟨inside h α,?_,?_,?_,fun c _ n => equation h g b₀ D c n,
    fun c _ _ n y => path h g b₀ c n y⟩
  · intro i y
    rw [lower_parity h g b₀ (inside h α),lower_parity h g b₀ y]
    have v₀ (i : V) (t : area z α i) :
        p i % 2 = (F α).item.low.q i % 2 := by
      rw [←b₀.lower (z.step α) t,(z.step α).flipped]
      have x := ((z.step α).inside ((area_scope ..).mp t)).2
      simp only [flipPrice,Function.comp_apply,Equiv.symm_apply_apply,x]
      split_ifs <;> omega
    rw [←v₀ _ (inside h α),←v₀ _ y,←b₀.parity _ y,←b₀.parity _ (inside h α)]
  · have q₀ := h.correct.valid α
    constructor
    · simp [row,center,q₀.unit]
    intro i _ n
    rw [g.price,value,Function.comp_apply,Function.comp_apply,center,Equiv.apply_symm_apply]
    exact q₀.2 _ n
  intro i t
  exact if_pos ((area_scope ..).mp t)

end Live

end
end FastLDMI.Tier.Rewrite
