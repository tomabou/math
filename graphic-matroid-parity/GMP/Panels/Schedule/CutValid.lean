import GMP.Panels.Schedule.CutLabels

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u : ℕ} {y : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}
  {W : Finset (Node n m)}

open Sum GMP.Search.Names GMP.Shell.Meta
open scoped Classical

variable {J K : h.Peak} {p : h.Loose} {g : h.Group} {z : Fin n}

variable {v : h.Tile} {d : h.Draft} {q : Option (Node n m)}
variable {b c : Bool} {r w : Row n m}

open Face.Stair

variable {c₁ c₂ : h.Terminal} {p₁ p₂ : h.Plug} {C E : SignalSpace n m}


open Ancestry GMP.Search.Cuts.Family

theorem base_lt_pass (hi : h.family.keep k i) : h.base i < k := by
  have b := (h.range hi.1 (h.split hi.1).2.1).1
  rw [(h.frame.date.records i hi.1).1] at b
  exact b.trans_lt (h.past _ (h.frame.date.member hi.1))

theorem cut_node (c : Charts) (i : ℕ) :
    GMP.Panels.Cuts.Setup.node c.1 i = cut c i := rfl

/-- Every proper event in the bucket schedule belongs to a unique peak,
and the physical intervals are nested in nondecreasing base order. -/
theorem cuts_valid (small : k ≤ n + 1) :
    GMP.Panels.Cuts.Setup.Valid h.charts.1 (6*GMP.Tree.capacity n m) := by
  constructor
  · intro i lt
    rw [h.table_size] at lt
    have b := h.charts_ready.bounds lt
    rw [cut_node h.charts]
    exact Nat.lt_trans b.1 b.2
  · intro i lt
    rw [h.table_size] at lt
    rw [cut_node h.charts]
    rcases h.cut_or_blank lt with ⟨j,hj,rfl⟩|blank
    · rw [(h.read_cut hj).1]
      have := h.base_lt_pass hj
      unfold GMP.Tree.capacity
      omega
    rw [blank.1]
    omega
  · intro i on
    obtain ⟨J,_,_,owner⟩ := h.proper_label on
    rw [cut_node h.charts]
    rw [owner,h.table_size,← h.outer_id J]
    exact h.cut_lt (h.peak J).1
  · intro i on
    have lt := on.1
    rw [h.table_size] at lt
    have b := h.charts_ready.bounds lt
    rw [cut_node h.charts]
    exact ⟨b.1,b.2.le⟩
  · intro i hi j hj l u
    obtain ⟨i,ki,_,rfl⟩ := h.proper_cases hi
    obtain ⟨j,kj,_,rfl⟩ := h.proper_cases hj
    simp only [cut_node h.charts] at l u ⊢
    have ci := h.cut_lt ki
    have cj := h.cut_lt kj
    have sub := (h.contains_wall ki kj).mp ⟨l,u⟩
    have nest := (h.charts_ready.nested ci cj).mp ⟨l,u⟩
    change (cut h.charts (h.CutId j)).stop ≤ (cut h.charts (h.CutId i)).stop ∧
      (cut h.charts (h.CutId i)).base ≤ (cut h.charts (h.CutId j)).base
    rw [(h.charts_ready.cut_info ci).2.2.2.2,(h.charts_ready.cut_info cj).2.2.2.2,
      (h.read_cut ki).1,(h.read_cut kj).1]
    exact ⟨h.fits.tree.nesting (h.fits.cut_valid ci) nest,h.base_le ki kj sub⟩

end GMP.Panels.FrozenChart
