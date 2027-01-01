import FastLDMI.Global.Finder.Panel

/-! # Comparing the number of virtual labels to the restored support -/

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

/-- Outside the named collection of exceptional top-level stars, all
selected prefix lengths can be paid by real axes. -/
def Affordable (s : Shelf h K) (H : Finset V) (α : ℕ) : Prop :=
  ∀ i, (h i).val ∉ H → ∀ j : s.Label i, (s.flags i).level j ≤ α * ((s.flags i).support j).card

def charged (t : Track G V) (hub : V → V) (H d : Finset V) :=
  d.filter fun i => hub i ∉ H ∨ i ∈ t.top d

theorem prefix_card (r : s.ranking.toTrack.Prefix d) (m : s.ranking.Encoded d p) (i : G) :
    (cut g i d).card ≤ (s.flags i).level (p i) := by
  let j : Part g i → ℕ := fun y => s.ranking.level y.val
  have v : Set.MapsTo j ↑(cut g i d) ↑(range ((s.flags i).level (p i))) := by
    intro y a
    have q := (m.can ((mem_cut g).mp a)).le
    rw [← s.levels] at q
    change _ ≤ (s.flags (g y.val)).level (p (g y.val)) at q
    rw [y.property] at q
    exact mem_range.mpr q
  have f : Set.InjOn j ↑(cut g i d) := by
    intro x y z w n
    exact Subtype.ext (r.unique _ ((mem_cut g).mp y) _ ((mem_cut g).mp w)
      (x.property.trans z.property.symm) n)
  exact (card_le_card_of_injOn j v f).trans_eq (card_range _)

theorem tip_card (r : s.ranking.toTrack.Prefix d) (m : s.ranking.Encoded d p) (i : G) :
    (cut g i (s.ranking.toTrack.top d)).card ≤ ((s.flags i).support (p i)).card := by
  by_cases b : (s.flags i).support (p i) = ∅
  · have e : (p i).val = h i := ((s.valid i).empty _ (p i).property).mp b
    suffices z : cut g i (s.ranking.toTrack.top d) = ∅ by rw [z,card_empty]; exact Nat.zero_le _
    apply eq_empty_iff_forall_notMem.mpr
    intro j n
    exact ((select_iff (p := p) j.property).mp (ends.mp ((m j).mp ((mem_cut g).mp n)))).2 e
  have z : (cut g i (s.ranking.toTrack.top d)).card ≤ 1 := by
    apply card_le_one.mpr
    intro x b y n
    exact Subtype.ext (r.top_unique ((mem_cut g).mp b) ((mem_cut g).mp n)
      (x.property.trans y.property.symm))
  exact z.trans (card_pos.mpr (nonempty_iff_ne_empty.mpr b))

end Shelf

end
end FastLDMI.Global.Finder
