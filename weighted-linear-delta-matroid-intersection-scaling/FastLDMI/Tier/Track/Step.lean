import FastLDMI.Tier.Track.Carry

/-! # Amortized structure on each side of the pivot -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Track
open Polar Bundle
noncomputable section

variable {V I K : Type} [DecidableEq V] [Fintype V] [DecidableEq I] [Fintype I] [Field K]
    {P R : Rep V K} {u : Polar.H V → K} {v : V → K} {i j : V}
    {J D : Finset V} {T S : Polar.Table V K} {A : Polar.Change V K} {k : V} {l : ℤ}
    {q p : V → ℤ} {B : Matrix V V K} {f : V → K}

open Arbor Traverse Sectional
variable {W : Type} [Fintype W] [DecidableEq W] {ρ : W → V}
    {E G E₀ : Book V K} {N N₀ H₀ L : Polar.Change V K} {Y Z : Bin V K}
    {o o₀ : W} {x y : Traverse.State V K} {s : Traverse.Entry V K}
    {a t m₀ : ℕ} {e : V ≃ Fin m₀} {F : Stream.Jobs V K a}
    {policy : Policy} {z : Route.Locus policy F}
    {α β : Fin a} {d₀ : t ≤ a} {θ : V → V}


variable {C : Finset V} {c : V → Prop} {w : V → ℤ} {m : V → V}
    {u u' : Store V K} {j₀ : Twig V K} {x₀ : Bed V K}


variable {σ : Rewrite.Selection V K}
    {a₀ : Axis V} {T₀ : Finset (Fin m₀)} {X : Stream.Square K m₀ a}
    {v₀ : Reform.Archive K a m₀} {R₀ : Matrix (Fin a) (Fin m₀) K}

namespace Trust
variable (h : Trust z e D σ θ Y) (r : Replay.Run z a₀ e B X T₀ v₀ R₀)
    (g : Rewrite.Playback z e T₀ v₀ α.val α.isLt.le σ Y u)
include h r g

theorem kept (b : Small z α) :
    Kept D σ.book.pay (F α).item.low.m (F α).item.scope
      (F α).item.low.q (F α).item.hub ∧
    Kept D (flipPrice σ.book.pay σ.pick) u.m (F α).item.scope u.q
      (Rewrite.center e v₀ α) := by
  by_cases n : (D ∩ (F α).item.scope).Nonempty
  · obtain ⟨i,p⟩ := n
    obtain ⟨t,d⟩ := mem_inter.mp p
    obtain ⟨W,u,v,ρ,P,s,y,c⟩ := h.inform α α.isLt i t d (b.old i ((Rewrite.area_scope ..).mpr d))
    exact h.shared b r g s y c
  exact ⟨fun i w => (n ⟨i,w⟩).elim,fun i w => (n ⟨i,w⟩).elim⟩

theorem old :
    Segment D σ.book.pay policy.threshold (z.stage α).m (z.stage (α.val+1)).m
      (F α).item.scope (F α).item.hub (z.stage α).q (z.stage (α.val+1)).q
      (F α).item.len := by
  have y := z.step α
  refine ⟨merge z α,y.good.hub,y.positive,fun _ n => (y.outside n).2.1,
    fun b _ a => Small.rise (z:=z) b a,?_⟩
  intro b i t k
  have q := (mem_inter.mp t).2
  have e := y.inside q
  have c : D ∩ (F α).item.scope ⊆ cell (F α).item.low.m i := by
    intro j u
    rw [mem_cell,← e.1,← (y.inside (mem_inter.mp u).2).1]
    exact mem_cell.mp (k u)
  have m := y.inside ((merge z α).before q (mem_cell.mpr (z.fixed α i).symm))
  rw [(y.inside y.good.hub).2,m.2,e.1]
  exact (h.kept r g b).1 _ t c

theorem fresh :
    Segment D (flipPrice σ.book.pay σ.pick) policy.threshold u.m
      (Rewrite.splice e F v₀ α u).m (F α).item.scope (Rewrite.center e v₀ α)
      u.q (Rewrite.splice e F v₀ α u).q (F α).item.len := by
  exact ⟨merge_new r g.toMarked,(Rewrite.area_scope ..).mp (Rewrite.Live.inside r α),
    (z.step α).positive,fun i n => (if_neg n).symm,fun _ _ y => if_pos y,
    fun b => (h.kept r g b).2⟩

end Trust


end
end FastLDMI.Tier.Track
