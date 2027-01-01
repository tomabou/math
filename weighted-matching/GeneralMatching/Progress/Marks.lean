import GeneralMatching.Progress.Count

/-! 印の期間不変条件。未被覆の余裕を全切断で保ち、一点成分の評価も記録する。 -/
namespace GM
open Finset Marks Move
noncomputable section

def spots (m : Market) (t : ℕ → ℕ) :=
  m.D.filter fun j => (m.members j).card = 1 ∧ 0 < bundle m t j

def sparseMarks (G : Network) (m : Market) (L : ℕ) (t : ℕ → ℕ) :=
  ∃ f, Assign m.A m.D m.R f ∧ L*(vacant m.A m.D f ∩ spots m t).card ≤ 2*G.V.card

structure Marked (F : Tree) (G : Network) (m : Market) (L : ℕ) (t : ℕ → ℕ) : Prop where
  cap : ∀ i ∈ m.V, t i + 1 ≤ 2*(F.tips i).card
  outside : ∀ i ∉ m.V, t i = 0
  room : Room m.A m.D m.R L (bundle m t)
  sparse : sparseMarks G m L t

def carried (F : Tree) (N : Nodes) (t : ℕ → ℕ) (i : ℕ) := ∑ j ∈ block F N i, t j
def bonus (F : Tree) (N : Nodes) (t : ℕ → ℕ) (i : ℕ) :=
  if i ∈ N ∨ carried F N t i = 0 then 1 else (0:ℕ)
def weight (F : Tree) (N : Nodes) (t : ℕ → ℕ) (i : ℕ) := carried F N t i + bonus F N t i

def tentative (F : Tree) (P Z : Nodes) (w t : ℕ → ℕ) (v : ℕ) :=
  if v ∈ P then w v else if F.top v ∈ Z then t v else 0

variable {F : Tree} {G : Network} {K : Cycles} {R H J N : Nodes}
  {L : ℕ} {x w f t : ℕ → ℕ} {c y b r : ℕ → Money} {i j e : ℕ} {m : Market}

@[simp] theorem mem_spots : i ∈ spots m t ↔
    i ∈ m.D ∧ (m.members i).card = 1 ∧ 0 < bundle m t i := mem_filter

theorem spots_sub (m : Market) (t : ℕ → ℕ) : spots m t ⊆ m.D := filter_subset _ _

theorem Marked.empty (m : Market) (L : ℕ) (d : ∀ i ∈ m.V, i ∈ F.I) :
    Marked F G m L 0 := by
  obtain ⟨f,hf⟩ := m.feasible
  have z : bundle m 0 = 0 := by funext i; simp [bundle]
  refine ⟨?_,fun _ _ => rfl,by rw [z]; exact hf.room L,f,hf,?_⟩
  · intro i hi
    have := card_pos.mpr (Tree.tips_present (d _ hi))
    simp only [Pi.zero_apply]; omega
  · simp [spots,z]

theorem positive_weight (F : Tree) (N : Nodes) (t : ℕ → ℕ) (i : ℕ) : 0 < weight F N t i := by
  unfold weight bonus
  split <;> omega

namespace Partition
variable (p : Partition F G R N m) (marked : Marked F G m L t)
include p

theorem tips (i : ℕ) : Parts (F.tips i) (block F N i) F.tips := by
  unfold block
  split
  · exact Tree.child_tips (p.branch ‹_›)
  · exact Parts.single ..

omit p in
theorem block_sub (hi : i ∈ F.R) : block F N i ⊆ F.I :=
  fun _ hv => F.sub _ (F.roots hi) (in_block hi hv)

theorem group_value (t : ℕ → ℕ) (hi : i ∈ m.D) : carried F N t i = bundle m t i := by
  rw [carried,←p.groups _ hi]
  rfl

include marked

theorem unused (hi : i ∈ F.R) (hn : i ∉ m.D) : carried F N t i = 0 :=
  sum_eq_zero fun _ hv => marked.outside _ (fun hm => hn (p.actual hi hv hm))

theorem carried_total :
    (∑ i ∈ F.R, carried F N t i) = ∑ i ∈ m.V, t i := by
  rw [←sum_subset p.right (f:=carried F N t) (fun i hi hn => p.unused marked hi hn),
    sum_congr rfl (fun i hi => p.group_value t hi),bundle_total]

theorem carried_out (h : F.OddTree) (hi : i ∈ F.R) :
    weight F N t i + 1 ≤ 2*(F.tips i).card := by
  have space : carried F N t i + (block F N i).card ≤ 2*(F.tips i).card := by
    have le (j) (hj : j ∈ block F N i) : t j + 1 ≤ 2*(F.tips j).card := by
      by_cases hv : j ∈ m.V
      · exact marked.cap j hv
      · rw [marked.outside _ hv]
        have := card_pos.mpr (Tree.tips_present (block_sub hi hj)); omega
    have t := sum_le_sum le
    rw [sum_add_distrib,←mul_sum,←(p.tips i).card] at t
    simpa [carried] using t
  unfold weight bonus
  by_cases hn : i ∈ N
  · have size : 3 ≤ (block F N i).card := by rw [block,if_pos hn]; exact h.large _ (p.branch hn)
    split <;> omega
  · have one : (block F N i).card = 1 := by rw [block,if_neg hn,card_singleton]
    have := card_pos.mpr (Tree.tips_present (F.roots hi))
    simp only [hn,false_or]
    split <;> omega

omit marked in
theorem absent (hi : i ∈ m.D) (hn : i ∉ spots m t) : bonus F N t i = 1 := by
  unfold bonus
  by_cases h : i ∈ N
  · exact if_pos (.inl h)
  have one : (m.members i).card = 1 := by rw [p.groups _ hi,block,if_neg h,card_singleton]
  have z : bundle m t i = 0 := Nat.eq_zero_of_not_pos (fun e => hn (mem_spots.mpr ⟨hi,one,e⟩))
  rw [p.group_value _ hi,z,if_pos (Or.inr rfl)]

end Partition
end
end GM
