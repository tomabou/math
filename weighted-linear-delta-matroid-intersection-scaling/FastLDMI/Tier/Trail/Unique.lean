import FastLDMI.Tier.Track.Eligible

/-! # Unsealed coordinates are determined by their stored arrays -/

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



theorem unique (a : Stored E Y c h q N j₀) (b : Stored G Z c h p N₀ j₀)
    (u : EmptyOn Y c) (v : EmptyOn Z c) (s : Arbor.Span c ρ) :
    block ρ N = block ρ N₀ := by
  induction j₀ generalizing W c h q p N N₀ with
  | point =>
    cases a with
    | point d f =>
      cases b with
      | point r j => rw [singleton_map d f s,singleton_map r j s]
  | pair =>
    cases a with
    | pair d f =>
      cases b with
      | pair r j => rw [pair_map s d f,pair_map s r j]
  | fork l f x g ih =>
    obtain ⟨A,e,k⟩ := free_tag a u
    obtain ⟨B,y,t⟩ := free_tag b v
    obtain ⟨i,hi⟩ := s.fill _ e.center
    rw [e.map s i hi,y.map s i hi]
    congr 1
    rw [← (e.low.localMap s).weave,← (y.low.localMap s).weave]
    congr 1
    funext r
    rw [block_block,block_block]
    obtain ⟨j,_,z⟩ := mem_image.mp r.property
    have r₀ := Sheet.child s (x:=x) r
    rw [← z] at r₀
    exact ih _ (k.stored _ (s.mem j)) (t.stored _ (s.mem j))
      (fun _ i => u _ i.1) (fun _ i => v _ i.1) r₀

end
end FastLDMI.Tier.Trail
