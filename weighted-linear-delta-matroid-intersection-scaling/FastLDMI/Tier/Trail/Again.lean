import FastLDMI.Tier.Trail.Fresh

/-! # A switch already selected in this call stays certified during deeper openings -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Trail
open Polar Bundle
noncomputable section

variable {V I K : Type} [DecidableEq V] [Fintype V] [DecidableEq I] [Fintype I] [Field K]
    {P R : Rep V K} {u : Polar.H V → K} {v r : V → K} {h i j : V}
    {J D : Finset V} {T S : Polar.Table V K} {A : Polar.Change V K} {k : V} {l : ℤ}
    {q p : V → ℤ} {B : Matrix V V K} {f : V → K} {g : V → I}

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

open Rewrite Track



variable {d : Finset V}

theorem prior (h : History policy.threshold d m w Z (z.stage a))
    (b : Small z α) (j : Hit d (Rewrite.area z α)) :
    Medal d m w (Rewrite.area z α) (F α).item.hub (z.stage (α.val+1)).q
      ((z.stage (α.val+1)).nodes (F α).item.hub) ∧
      EmptyOn Z (Rewrite.area z α) := by
  have s := h.back (z:=z) α.isLt
  obtain ⟨i,u,mw⟩ := j
  have j : Hit d (Rewrite.area z α) := ⟨i,u,mw⟩
  have y := s.tags i
  have p := s.same i
  rw [Rewrite.fixed_area z α u] at y p
  rw [show (z.stage (α.val+1)).m i = (F α).item.hub from u] at y
  refine ⟨?_,fun k g => (p j k g).symm.trans (b.old _ g)⟩
  obtain ⟨_,_,v⟩ := old_tag (z.step α) b.free
  rw [v,Tag] at y
  rw [v]
  exact (y j).1 b.card

theorem again (h : Trust z e D σ θ Y) (b : Small z α)
    (r : Replay.Run z a₀ e B X T₀ v₀ R₀)
    (g : Playback z e T₀ v₀ α.val α.isLt.le σ Y u)
    (m : Medal d σ.book.mate σ.book.pay (Rewrite.area z α) (F α).item.hub
      (z.stage (α.val+1)).q ((z.stage (α.val+1)).nodes (F α).item.hub))
    (off : ∀ i, Rewrite.area z α i → i ∉ D) :
    Local z e v₀ α σ u d := by
  obtain ⟨W,x₀,y,ρ,a,j⟩ := m
  obtain ⟨E,N,x,v⟩ := h.stakes.active e α
  obtain ⟨Q,A,f₀,p₀,t₀⟩ := Origin.load e (z.step α) v
  obtain ⟨w,l⟩ := Live.remake r g t₀ x
  have e₀ := h.clear _ b
  have tr := relate a v t₀.ordinary x l (part_block a (Live.grouped r α.isLt)
    (scope_closed z α) N σ.pick)
  rw [show pull ρ σ.pick = ∅ by rw [h.chosen,b.chosen a,empty_pull a off]] at tr
  have y₀ := j E _ N v b.old ⟨x.mate,x.pay⟩
  have k := lift y₀ tr (closed_price a r (Live.marked r g.toMarked))
    (by intro i p; simp at p) (by intro i p; simp at p)
    (Track.zero v b.old a) (Track.zero l.stored e₀ a)
  exact medal l.stored e₀ a ⟨fun _ _ => rfl,fun _ _ => rfl⟩ k

end
end FastLDMI.Tier.Trail
