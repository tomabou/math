import FastLDMI.Tier.Trail.Back

/-! # Activity is invariant under an untwisted filtered isometry -/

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



theorem lift (p : FullPrice S D) (g : Polar.Table.Relation T S ∅ A)
    (u : Preserves T.q S.q A) (a : S.legal ∅) (b : T.legal ∅)
    (x : S.Exact ∅ (graph ∅ 0)) (y : T.Exact ∅ (graph ∅ 0)) : FullPrice T D := by
  have e : D ∆ (∅:Finset V) = D := by ext; simp [mem_symmDiff]
  obtain ⟨t,P,w,n⟩ := p
  have r := g.exact u t w
  have v := (g.inputs D).mpr t
  rw [e] at r v
  refine ⟨v,_,r,?_⟩
  intro z
  have j := g.inv u.toIso
  have a₀ := j.exact u.inv v (r.change z)
  have b₀ := j.exact u.inv b y
  rw [e] at a₀
  rw [show (∅:Finset V) ∆ ∅ = ∅ by simp] at b₀
  exact n ((Polar.Layer.unique w a₀).trans (Polar.Layer.unique b₀ x))

end
end FastLDMI.Tier.Trail
