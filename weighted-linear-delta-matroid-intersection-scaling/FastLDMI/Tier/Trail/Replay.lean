import FastLDMI.Tier.Trail.Step

/-! # Propagating the ordinary certificates while writing the replay -/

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

def Tags (b : ℕ) (J : Finset V) (σ : Rewrite.Selection V K)
    (x : Traverse.State V K) (u : Store V K) :=
  ∀ i, Tag b J σ.book.mate (flipPrice σ.book.pay σ.pick) (Rewrite.cell x i)
    (u.m i) u.q (u.nodes (u.m i))

theorem Growth.advance (z₀ : Growth z e D d J σ θ Y Z)
    (r : Replay.Run z a₀ e B X T₀ v₀ R₀)
    (g : Playback z e T₀ v₀ α.val α.isLt.le σ Y u)
    (t : Tags policy.threshold J σ (z.stage α) u) :
    Tags policy.threshold J σ (z.stage (α.val+1)) (splice e F v₀ α u) := by
  intro i
  by_cases a : Rewrite.area z α i
  · rw [fixed_area z α a,Live.inside_labels r α u a,
      show (splice e F v₀ α u).nodes (center e v₀ α) =
        node e F v₀ α u from Function.update_self ..,node,Tag]
    intro j
    refine ⟨fun b => z₀.combine ?_ r g j,?_⟩
    · rw [Track.measure (Rewrite.area_scope z α)] at b
      exact b
    intro k w
    rw [Install.part_eq g.toMarked w]
    exact t k
  rw [keep_eq z α a,Live.outside_labels r α u a,Live.outside_nodes r g.toMarked a]
  apply (t i).adjust (fun _ _ => Iff.rfl) _ (fun _ _ => rfl)
  intro j v
  have h := mt (next_closed z α v).mp a
  exact (if_neg (mt (area_scope z α _).mpr h)).symm

theorem Growth.play (z₀ : Growth z e D d J σ θ Y Z)
    (r : Replay.Run z a₀ e B X T₀ v₀ R₀)
    (g : Playback z e T₀ v₀ 0 (Nat.zero_le a) σ Y u)
    (h : Tags policy.threshold J σ (z.stage 0) u) (q : t ≤ a) :
    Tags policy.threshold J σ (z.stage t) (replay e F v₀ u t q) := by
  induction t with
  | zero => exact h
  | succ t ih =>
    exact z₀.advance (α:=⟨t,q⟩) r (Live.plays r g (Nat.le_of_succ_le q)) (ih _)

end
end FastLDMI.Tier.Trail
