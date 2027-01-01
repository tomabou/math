import FastLDMI.Tier.Trail.Any
import FastLDMI.Tier.Trail.Tag
import FastLDMI.Small.Spec

/-! # The hypothesis required by the local small-component repair -/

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



variable {H₁ : Input V K} {B₁ : Matrix V V K}

theorem Tag.marked (p : Tag t D H₁.mate H₁.pay c h q j₀)
    (b : Inventory.size c < t) (s : Alt H₁.mat)
    (a : Arbor.Real H₁ c h q B₁ j₀) :
    FastLDMI.Small.Marked H₁ D c h q B₁ j₀ := by
  induction a with
  | point => exact .point
  | pair => exact .pair
  | @fork c h q L l f x N₀ y r k ih =>
    rw [Tag] at p
    refine .fork r ?_ ?_
    · rintro ⟨i,w,d⟩ U _ _ e g
      have v := (p ⟨i,d,w⟩).1 b
      obtain ⟨M,z⟩ := onPart H₁ c L
      have u := store_plain s (.fork r k) z
      rw [← plain_tile z g]
      exact (v.any u (fun _ _ => rfl) ⟨fun _ _ => rfl,fun _ _ => rfl⟩ g).2
    intro i a
    refine ih i a ?_ ((Inventory.size_mono (fun _ p => p.1)).trans_lt b)
    by_cases d : Hit D c
    · exact (p d).2 _ a
    exact Tag.miss (fun ⟨j,u,n⟩ => d ⟨_,u.1,n⟩)

end
end FastLDMI.Tier.Trail
