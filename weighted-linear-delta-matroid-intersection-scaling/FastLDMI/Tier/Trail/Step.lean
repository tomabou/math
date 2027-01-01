import FastLDMI.Tier.Trail.Again

/-! # Disjointness of old and new choices on a small scope -/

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

structure Growth (z : Route.Locus policy F) (e : V ≃ Fin m₀) (D d J : Finset V)
    (σ : Rewrite.Selection V K) (θ : V → V) (Y Z : Bin V K) : Prop where
  trust : Trust z e D σ θ Y
  history : History policy.threshold d σ.book.mate σ.book.pay Z (z.stage a)
  adjust : ∀ α, Small z α → ∀ i, Rewrite.area z α i →
    (i ∈ J ↔ i ∈ d ∨ i ∈ D)
  stable : ∀ α, Small z α → Hit d (Rewrite.area z α) → EmptyOn Z (Rewrite.area z α) →
    ∀ i, Rewrite.area z α i → i ∉ D
  visible : ∀ i ∈ J, Y.owner i = none

theorem Growth.combine (z₀ : Growth z e D d J σ θ Y Z) (b : Small z α)
    (r : Replay.Run z a₀ e B X T₀ v₀ R₀)
    (g : Playback z e T₀ v₀ α.val α.isLt.le σ Y u)
    (j : Hit J (Rewrite.area z α)) :
    Local z e v₀ α σ u J := by
  have a := z₀.adjust α b
  by_cases hit : Hit d (Rewrite.area z α)
  · obtain ⟨w,k⟩ := prior z₀.history b hit
    have n := z₀.stable α b hit k
    have h := again z₀.trust b r g w n
    refine Medal.adjust h ?_ (fun _ _ => rfl) (fun _ _ => rfl)
    intro i v
    rw [a _ v,or_iff_left (n _ v)]
  have x (i : V) (p : Rewrite.area z α i) : i ∈ D ↔ i ∈ J := by
    rw [a _ p,or_iff_right (show i ∉ d from fun t => hit ⟨_,p,t⟩)]
  obtain ⟨i,t,q⟩ := j
  have h := fresh z₀.trust b r g ⟨i,t,(x i t).mpr q⟩
  exact Medal.adjust h x (fun _ _ => rfl) (fun _ _ => rfl)

end
end FastLDMI.Tier.Trail
