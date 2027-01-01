import FastLDMI.Blocking.Pipe.Tier.Orphans

/-! Each packet needs at most four more retained axes than the entire physical pivot. This bound is independent of its number of virtual labels. -/

namespace FastLDMI.Blocking.Tree.Tier
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Micro Arms Arms.Dag Polar Finset
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags mask compact)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section


variable {K V : Type} [Field K] [DecidableEq V] [Fintype V]
  {A B C D E : Matrix V V K} {W X Y Q S T H : Finset V} {i j u v : V}

open Arms.Restore
namespace Defect
variable {s : Latch V} {g : V → V} {b : Site V K} {f y : V → K}
  {c d e : K} {k : V} {z : Finset V → ℕ} {M : ℕ}

theorem local_rank (seg : Segmented g B S T s z M) (p : s.Sound A W)
    (a : Alt A) (v : Q ⊆ W) (u : X ⊆ S) (l : H ⊆ T) (h : Whole g H)
    (e : Q = X ∪ H) (x : Y ⊆ H) (m : Used g A b Y) :
    (s.trim Y).card ≤ (s.trim Q).card + 4 := by
  obtain ⟨F,_,left,k⟩ := seg.partial_size
  have r : H ⊆ Q := e.symm ▸ subset_union_right
  have y := orphan_count p a v (x.trans r) m
  have b₀ := k H l h
  have f := k Y (x.trans l) m.packet.whole
  have w : s.links Q \ Y ⊆ (F ∩ H) \ (F ∩ Y) := by
    intro i n
    obtain ⟨d,c⟩ := mem_sdiff.mp n
    obtain ⟨t,q,_⟩ := s.mem_links.mp d
    rw [e] at t
    have j : i ∈ H := (mem_union.mp t).resolve_left fun b =>
      Bool.false_ne_true ((seg.plain _ (u b)).symm.trans q)
    exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨left _ (l j) q,j⟩,fun z => c (mem_inter.mp z).2⟩
  have l₁ := card_le_card w
  have l₂ := card_sdiff_add_card_eq_card (inter_subset_inter (Subset.refl F) x)
  have l₃ := card_sdiff_add_card_inter (s.links Q) Y
  have l₄ := card_sdiff_add_card_inter (s.links Q ∩ Y) (s.links Y)
  have l₅ := card_le_card (inter_subset_right (s₁:=s.links Q ∩ Y) (s₂:=s.links Y))
  have l₆ := Latch.trim_card p.toWell Y
  have l₇ := Latch.trim_card p.toWell Q
  have l₈ := card_le_card r
  unfold orphan at y
  omega

end Defect

end
end FastLDMI.Blocking.Tree.Tier
