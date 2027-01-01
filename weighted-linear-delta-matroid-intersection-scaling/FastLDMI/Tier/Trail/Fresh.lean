import FastLDMI.Tier.Trail.Lift

/-! # A fresh switch has a nonscalar exact response in the new coordinates -/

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



variable {b n : ℕ}

def Local (z : Route.Locus policy F) (e : V ≃ Fin m₀) (v₀ : Reform.Archive K a m₀)
    (α : Fin a) (σ : Rewrite.Selection V K) (u : Store V K) (D : Finset V) :=
  Medal D σ.book.mate (flipPrice σ.book.pay σ.pick) (Rewrite.area z α)
    (Rewrite.center e v₀ α) (splice e F v₀ α u).q (node e F v₀ α u)

theorem fresh (h : Trust z e D σ θ Y) (b : Small z α)
    (r : Replay.Run z a₀ e B X T₀ v₀ R₀)
    (g : Playback z e T₀ v₀ α.val α.isLt.le σ Y u)
    (j : Hit D (Rewrite.area z α)) :
    Local z e v₀ α σ u D := by
  obtain ⟨i,t,d⟩ := j
  obtain ⟨W,u₀,v,ρ,P,s,y,n⟩ :=
    h.inform α α.isLt i d ((Rewrite.area_scope ..).mp t) (b.old i t)
  have a : Arbor.Span (Rewrite.area z α) ρ := by
    rw [show Rewrite.area z α = (fun i => i ∈ (F α).item.scope) from
      funext fun i => propext (Rewrite.area_scope z α i)]
    exact s
  have f := z.step α
  obtain ⟨o,t⟩ := s.fill _ f.good.hub
  have sl : DTree.Slice (z.stage (α.val+1)) ρ o := ⟨by rw [t]; exact a⟩
  obtain ⟨E,N,x,v⟩ := h.stakes.active e α
  have m := agreement α.isLt h.legal h.roots sl
    ((Track.size_eq s).symm ▸ b) (E:=E) (N:=N) (by rw [t]; exact v) e
  obtain ⟨Q,A,f₀,p₀,t₀⟩ := Origin.load e f v
  obtain ⟨w,l⟩ := Live.remake r g t₀ x
  have e₀ := h.clear _ b
  have tr := relate a v t₀.ordinary x l (part_block a (Live.grouped r α.isLt)
    (scope_closed z α) N σ.pick)
  rw [show pull ρ σ.pick = pull ρ D by rw [h.chosen,b.chosen a]] at tr
  have r₀ := closed_price a r (Live.marked r g.toMarked)
  have k := twin tr r₀ (by intro i p; simp at p) (by intro i p; simp at p)
    (Track.zero v b.old a) (Track.zero l.stored e₀ a) y.2 m n
  exact medal l.stored e₀ a ⟨fun _ _ => rfl,fun _ _ => rfl⟩ k.2

end
end FastLDMI.Tier.Trail
