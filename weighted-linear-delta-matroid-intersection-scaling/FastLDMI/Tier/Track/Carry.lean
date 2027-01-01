import FastLDMI.Tier.Track.Twin

/-! # Transporting the exposure witness to the two physical tables -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Track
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

open Rewrite

structure Trust (z : Route.Locus policy F) (e : V ≃ Fin m₀) (D : Finset V)
    (σ : Rewrite.Selection V K) (θ : V → V) (Y : Bin V K) : Prop where
  inform : DTree.Informs z e a D
  roots : z.contact = Route.roots (z.stage 0)
  legal : Rewrite.Choice (z.stage 0) D θ
  chosen : σ.pick = Rewrite.physical (z.stage 0) D
  stakes : Available σ (z.stage a)
  clear : ∀ α, Small z α → EmptyOn Y (Rewrite.area z α)

theorem Trust.shared {P₀ : Rep W K} (h : Trust z e D σ θ Y) (b : Small z α)
    (r : Replay.Run z a₀ e B X T₀ v₀ R₀)
    (g : Playback z e T₀ v₀ α.val α.isLt.le σ Y u)
    (s : Arbor.Span (fun i => i ∈ (F α).item.scope) ρ)
    (y : DTree.Faced z e α.isLt ρ (pull ρ D) P₀)
    (n : Armed P₀) :
    Kept D σ.book.pay (F α).item.low.m (F α).item.scope
      (F α).item.low.q (F α).item.hub ∧
    Kept D (flipPrice σ.book.pay σ.pick) u.m (F α).item.scope u.q
      (Rewrite.center e v₀ α) := by
  have a : Arbor.Span (Rewrite.area z α) ρ := by
    rw [show Rewrite.area z α = (fun i => i ∈ (F α).item.scope) from
      funext fun i => propext (Rewrite.area_scope z α i)]
    exact s
  have f := z.step α
  obtain ⟨o,t⟩ := s.fill _ f.good.hub
  have sl : DTree.Slice (z.stage (α.val+1)) ρ o := ⟨by rw [t]; exact a⟩
  obtain ⟨E,N,x,v⟩ := h.stakes.active e α
  have m := agreement α.isLt h.legal h.roots sl
    ((size_eq s).symm ▸ b) (E:=E) (N:=N) (by rw [t]; exact v) e
  obtain ⟨Q,A,f₀,p₀,t₀⟩ := Origin.load e f v
  obtain ⟨w,l⟩ := Live.remake r g t₀ x
  have e₀ := h.clear _ b
  obtain ⟨f₁,m₁,u₀⟩ := old_tag f b.free
  have v₀' := v
  rw [u₀] at v₀'
  obtain ⟨_,br,v₁⟩ := free_tag v₀' b.old
  obtain ⟨_,br',v₂⟩ := free_tag l.stored e₀
  have tr := relate a v br.ordinary x l (part_block a (Live.grouped r α.isLt)
    (scope_closed z α) N σ.pick)
  rw [show pull ρ σ.pick = pull ρ D by rw [h.chosen,b.chosen a]] at tr
  have r₀ := closed_price a r (Live.marked r g.toMarked)
  have k := twin tr r₀ (by intro i p; simp at p) (by intro i p; simp at p)
    (zero v b.old a) (zero l.stored e₀ a) y.2 m n
  exact ⟨fork a br v₁ b.old (Rewrite.area_scope z α) (fun i c => (x.pay i c).symm)
    k.1.1 k.1.2,
    fork a br' v₂ e₀ (Rewrite.area_scope z α) (fun _ _ => rfl) k.2.1 k.2.2⟩


end
end FastLDMI.Tier.Track
