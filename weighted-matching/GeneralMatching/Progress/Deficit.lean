import GeneralMatching.Progress.Loss

/-! 補題 6、式 (6) と (7)。任意の切断での不足数を評価して最適な印の切断に適用する。 -/
namespace GM.Play
open Finset Marks Move
noncomputable section
variable {F : Tree} {G : Network} {K : Cycles} {R H J N S : Nodes}
  {L : ℕ} {x w f t t' : ℕ → ℕ} {c y b r : ℕ → Money} {i j e : ℕ} {m m' : Market}
  (h : Play F G K R N m c y L t b r x)
  (p : Region (nextGraph F G y b r) (F.frontier (newcomers F y b r)) (nextEdges F G c y b r) m')

include h p

theorem compare_cut (hs : S ⊆ m'.A) (hj : J ⊆ m'.D) (tr : Trapped m'.D m'.R S J) :
    ∃ a b' : ℕ, m'.deficit + S.card + a + b' ≤ m.deficit + J.card ∧
    (∑ i ∈ m.V, t i) + awards F N t b ≤ (∑ j ∈ good m' J, offers F G N L t x b j) +
      L*a + L*b' := by
  let H := good m' J
  let Q := downSet F G L b x
  let E := Q ∪ hit F G L x y b r H
  let P := upSet F b
  obtain ⟨U,sub,old,eq,ca⟩ := h.loss_old E
  obtain ⟨f,a,cb⟩ := h.target_room.free h.width (H:=P\H) sdiff_subset
  let W := vacant (targets F G L b r x) P f
  have ct := h.count (p.barrier tr) h.sub sub old a
  rw [p.value hs hj,eq] at ct
  refine ⟨(U ∩ E).card,(W ∩ (P\H)).card,?_,?_⟩
  · unfold E W Q H P
    omega
  · have hg : H ⊆ F.frontier (newcomers F y b r) := (filter_subset _ _).trans p.right
    exact (h.loss hg).trans (add_le_add (add_le_add le_rfl ca) cb)

theorem decreasing : m'.deficit ≤ m.deficit := by
  obtain ⟨a,d,hc,_⟩ := h.compare_cut p (empty_subset _) (empty_subset _)
    (fun i hi => (notMem_empty i hi).elim)
  rw [card_empty] at hc; omega

theorem saved (k : Retained m' L (offers F G N L t x b) t') :
    (∑ i ∈ m.V, t i) + awards F N t b ≤
      (∑ i ∈ m'.V, t' i) + L*(m.deficit-m'.deficit) := by
  obtain ⟨S,hs,J,hj,tr,eq⟩ := k.certificate Subset.rfl
  obtain ⟨a,b',ct,los⟩ := h.compare_cut p hs hj tr
  have le := Nat.mul_le_mul_left L ct
  simp only [Nat.mul_add] at le
  rw [Nat.mul_sub]
  omega

theorem mark_cap (k : Retained m' L (offers F G N L t x b) t') (hi : i ∈ m'.V) :
    t' i + 1 ≤ 2*(h.keep.prune.tips i).card := by
  rw [Tree.Keep.prune_tips]
  exact (Nat.add_le_add_right (k.below _ hi) 1).trans (h.offer_cap (p.right hi))

end
end GM.Play
