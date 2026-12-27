import GeneralMatching.Progress.Marks

/-! 分解・乗数・価格と印を一つの更新に対応付ける。 -/
namespace GM
open Finset Marks Move
noncomputable section

structure Play (F : Tree) (G : Network) (K : Cycles) (R N : Nodes) (m : Market)
    (c y : ℕ → Money) (L : ℕ) (t : ℕ → ℕ) (b r : ℕ → Money) (x : ℕ → ℕ) : Prop
    extends Change F G K R c y L (weight F N t) b r x where
  stage : Partition F G R N m
  sub : R ⊆ G.E
  marks : Marked F G m L t
  width : 0 < L
  zero : ∀ i ∈ F.branch, y i = 0 ↔ i ∈ N

variable {F : Tree} {G : Network} {K : Cycles} {R H J N : Nodes} {Q : Graph}
  {L n : ℕ} {x w f t : ℕ → ℕ} {c y b r : ℕ → Money} {i j e : ℕ} {m : Market}

def offers (F : Tree) (G : Network) (N : Nodes) (L : ℕ) (t x : ℕ → ℕ) (b : ℕ → Money) :=
  tentative F (upSet F b) (still F G L b x) (weight F N t) t

def awards (F : Tree) (N : Nodes) (t : ℕ → ℕ) (b : ℕ → Money) :=
  ∑ i ∈ upSet F b, bonus F N t i

theorem Trial.play {A : Nodes} {p : ℕ → ℝ} {d : Twin.Objective}
    {l : Coins.Draw Q → Twin.Clauses} {a : Coins.Draw Q → Twin.Result}
    (h : Trial Q F G K R A p L (weight F N t) n d l a)
    (parts : Partition F G R N m) (marks : Marked F G m L t)
    (eq : N = F.branch \ A) (s : Coins.Draw Q) :
    let cost := dyedCost F G R A Q.n (Coins.sample s)
    let py := tint A p (Coins.sample s)
    let z := Twin.project (Twin.price (a s))
    ∃ x : ℕ → ℕ, Play F G K R N m cost py L t (inc z) (push F py (dec F z)) x ∧
      ∀ e ∈ outsideSet F G,
        Twin.read (a s) (edgeRow G.toEnds (slack F G.toEnds cost py) e) = x e := by
  obtain ⟨x,hc,hx⟩ := h.change s
  refine ⟨x,⟨hc,parts,h.base.validR,marks,h.width,?_⟩,hx⟩
  intro i hi
  rw [eq,mem_sdiff,and_iff_right hi]
  by_cases ha : i ∈ A
  · have pos := Coins.sample_pos s ((h.nodes _ ha).trans_le (Nat.le_add_right _ Q.m))
    refine ⟨fun e => ?_,fun k => (k ha).elim⟩
    have a := congrArg secondPrice e
    change slice A (Coins.sample s) i = 0 at a
    rw [slice,if_pos ha] at a
    exact (pos.ne' a).elim
  · rw [tint,(h.base.fresh i hi ha).2,slice,if_neg ha]
    exact iff_of_true rfl ha

namespace Play
variable (h : Play F G K R N m c y L t b r x)
include h

theorem weight_cap (hi : i ∈ F.R) : weight F N t i + 1 ≤ 2*(F.tips i).card :=
  h.stage.carried_out h.marks h.odd hi

theorem total_weight : (∑ i ∈ F.R, weight F N t i) ≤ 2*G.V.card := by
  have a := F.mass _ (fun _ hi => h.weight_cap hi)
  rw [h.leaves] at a
  omega

theorem remains (hi : i ∈ still F G L b x) :
    i ∈ newcomers F y b r ↔ i ∉ N := by
  obtain ⟨hr,hp,hq⟩ := mem_still.mp hi
  have ha := F.roots hr
  have eq : updated F y b r i = y i := by
    rw [updated,adjust,slice,if_pos hr,h.no_rise hr hp,h.quiet hr hq _ (F.self _ ha),
      sub_self,add_zero]
  rw [newcomers,mem_kept,and_iff_right ha,eq]
  by_cases hl : i ∈ F.leaves
  · exact iff_of_true (.inl hl) (fun hn => (Tree.mem_branch.mp (h.stage.branch hn)).2 hl)
  have hb := Tree.mem_branch.mpr ⟨ha,hl⟩
  rw [or_iff_right hl,←h.zero _ hb]
  exact ⟨fun t => t.ne',fun ne => lt_of_le_of_ne (h.dual.sign _ hb) (Ne.symm ne)⟩

theorem same_block (hi : i ∈ still F G L b x) : exposed F y b r i = block F N i := by
  obtain ⟨hr,_,hq⟩ := mem_still.mp hi
  by_cases hn : i ∈ N
  · rw [block,if_pos hn]
    exact h.children (F.roots hr) (fun a => (h.remains hi).mp a hn) (h.quiet hr hq).frozen
  · rw [block,if_neg hn]
    exact h.keep.stays (h.keep.root ((h.remains hi).mpr hn) hr)

omit h in
theorem up_offer (hi : i ∈ upSet F b) : offers F G N L t x b i = weight F N t i := if_pos hi

omit h in
theorem still_offer (hi : i ∈ still F G L b x) (hj : j ∈ block F N i) :
    offers F G N L t x b j = t j := by
  obtain ⟨hr,hp,_⟩ := mem_still.mp hi
  have eq := Tree.top_eq hr (Partition.in_block hr hj)
  have hn : j ∉ upSet F b := fun hu => hp ((eq.symm.trans (Tree.own (mem_upSet.mp hu).1)).symm ▸ hu)
  rw [offers,tentative,if_neg hn,eq,if_pos hi]

theorem offer_cap (hi : i ∈ F.frontier (newcomers F y b r)) :
    offers F G N L t x b i + 1 ≤ 2*(F.tips i).card := by
  by_cases hp : i ∈ upSet F b
  · rw [up_offer hp]; exact h.weight_cap (mem_upSet.mp hp).1
  have pos := card_pos.mpr (Tree.tips_present (h.keep.small (h.keep.prune.roots hi)))
  have bound : t i + 1 ≤ 2*(F.tips i).card := by
    by_cases a : i ∈ m.V
    · exact h.marks.cap _ a
    · rw [h.marks.outside _ a]; omega
  rw [offers,tentative,if_neg hp]
  split <;> omega

end Play
end
end GM
