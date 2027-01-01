import FastLDMI.Tier.Trail.Replay

/-! # The reassembled forest carries all certificates at the physical prices -/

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



variable [DecidableEq K] {d : Finset V}

theorem launched
    (s : Choice (z.stage 0) D θ)
    (a : ∀ i ∈ J, (bin a₀ (z.stage 0) θ (incoming e v₀)).owner i = none) :
    Tags policy.threshold J σ (z.stage 0)
      (launch a₀ σ.book.mate (z.stage 0) e v₀ D θ) := by
  intro i
  by_cases h : Hit J (Rewrite.cell (z.stage 0) i)
  · obtain ⟨j,t,n⟩ := h
    have p := (Flux.owner a₀ _ s j).mp (a j n)
    rw [show (z.stage 0).m j = (z.stage 0).m i from t] at p
    simp only [launch,Function.comp_apply,leaves,s.within _ (z.fixed 0 i)]
    cases g : (z.stage 0).nodes ((z.stage 0).m i) with
    | point | pair => trivial
    | fork => rw [g] at p; exact (p trivial).elim
  exact Tag.miss h

theorem restore {u₀ : Store V K}
    (z₀ : Growth z e (pull e T₀) d J (selection G (z.stage 0) (pull e T₀))
      θ (bin a₀ (z.stage 0) θ (incoming e v₀)) Z)
    (r : Replay.Run z a₀ e B X T₀ v₀ R₀)
    (x : Unmarked G (z.stage 0)) (y : z.stage a = beginFrom u₀ Z) :
    let w := flipPrice G.pay (physical (z.stage 0) (pull e T₀))
    let b := bin a₀ (z.stage 0) θ (incoming e v₀)
    let f := rebuild a₀ G.mate (z.stage 0) e F v₀ (pull e T₀) θ
    History policy.threshold J G.mate w b (beginFrom f b) := by
  have g := Live.start r z₀.trust.roots z₀.trust.legal x
  have h := z₀.play r g
    (launched (σ:=selection G (z.stage 0) (pull e T₀)) z₀.trust.legal z₀.visible)
    (le_refl a)
  have p := Live.plays r g (le_refl a)
  refine ⟨z₀.visible,fun _ _ _ _ => rfl,?_⟩
  intro i
  have c : Rewrite.cell (z.stage a) i =
      Rewrite.cell (beginFrom (rebuild a₀ G.mate (z.stage 0) e F v₀ (pull e T₀) θ) Z) i := by
    ext j
    exact p.iff.symm
  have t := h i
  rw [c] at t
  exact t

end
end FastLDMI.Tier.Trail
