import FastLDMI.Global.Finder.Affordable
import FastLDMI.Global.Finder.Batch

/-! # Physical accounting of repeated and compressed stars -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Finder
open Polar Bundle Arms Arbor
noncomputable section

variable {V U G T I K J : Type} [Fintype V] [Fintype U] [Fintype G] [DecidableEq V]
    [DecidableEq U] [DecidableEq G] [Field K]
    {k : V} {g : V → G} {h : Heads g} {C : Change V K}
    {S : Table V K} {W : Finset V → Prop} {D : Finset V}
    {r f : V → K} {l : ℤ} {B : Matrix V V K}
    {a : Arms.Allowed g} {R : Table.Tables g K}
    {L : G → Type} {P : Rep V K}

namespace Shelf
variable {s : Shelf h K} {i : G} {x y : V} {d e : Finset V}
    {p q : ∀ i, s.Label i}


variable {α : ℕ} {H : Finset V}

theorem charged_part (r : s.ranking.toTrack.Prefix d) (m : s.ranking.Encoded d p)
    (u : s.Affordable H α) (b : 1 ≤ α) (i : G) :
    (cut g i (charged s.ranking.toTrack s.slots.hub H d)).card ≤
      α * ((s.flags i).support (p i)).card := by
  by_cases z : (h i).val ∈ H
  · have a : cut g i (charged s.ranking.toTrack s.slots.hub H d) ⊆
        cut g i (s.ranking.toTrack.top d) := by
      intro y e
      have t := (mem_filter.mp ((mem_cut _).mp e)).2
      apply (mem_cut _).mpr
      exact t.resolve_left (not_not.mpr (show Port.hub h y.val ∈ H from (Port.hub_at h y).symm ▸ z))
    exact (card_le_card a).trans ((tip_card r m i).trans (Nat.le_mul_of_pos_left _ b))
  have a : cut g i (charged s.ranking.toTrack s.slots.hub H d) ⊆ cut g i d :=
    fun _ j => (mem_cut _).mpr (mem_filter.mp ((mem_cut _).mp j)).1
  exact (card_le_card a).trans ((prefix_card r m i).trans (u i z _))

theorem charged_total (r : s.ranking.toTrack.Prefix d) (m : s.ranking.Encoded d p)
    (u : s.Affordable H α) (b : 1 ≤ α) {W : Finset V} (w : parts g W = s.flags.supports p) :
    (charged s.ranking.toTrack s.slots.hub H d).card ≤ α * W.card := by
  rw [Bundle.card_sum g,Bundle.card_sum g W,mul_sum]
  exact sum_le_sum fun i _ => (charged_part r m u b i).trans_eq
    (congrArg (fun z : Finset (Part g i) => α * z.card) (congrFun w i).symm)

end Shelf

end
end FastLDMI.Global.Finder
