import GeneralMatching.Forest.Slice

/-! 補題 9 の代数部分。指定閉路を下から解き、最後に旧記録を解く。 -/
namespace GM
open Finset
noncomputable section
variable {F : Tree} {G : Network} {K : Cycles} {S T : Nodes} {i j e : ℕ}

theorem Design.interpolate (h : Design F G K) (w : ℕ → ℝ) (sub : S ⊆ F.branch) :
    ∃ p : ℕ → ℝ, ∀ i ∈ S, ∀ e ∈ support K i, charge F G.toEnds p e = w e := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases emp : S = ∅
    · exact ⟨0,by simp [emp]⟩
    obtain ⟨i,hi,maxi⟩ := exists_max_image S (fun j => (F.D j).card) (nonempty_iff_ne_empty.mpr emp)
    obtain ⟨p,hp⟩ := ih _ (erase_ssubset hi) ((erase_subset ..).trans sub)
    obtain ⟨q,hq⟩ := (h.lower (sub hi)).independent (fun e => w e - charge F G.toEnds p e)
    refine ⟨fun j => p j + slice (F.C i) q j,?_⟩
    intro j hj e he
    rw [charge_add]
    have ai := F.branch_sub (sub hi)
    have aj := F.branch_sub (sub hj)
    by_cases heq : j = i
    · subst j
      rw [Tree.charge_child q ai (h.between (sub hi) he),hq _ he,add_sub_cancel]
    · have sm : i ∉ F.D j := fun hm => (not_lt.mpr (maxi j hj))
        (card_lt_card (Tree.strict aj hm (Ne.symm heq)))
      rw [Tree.internal_child q ai aj sm (h.between (sub hj) he),add_zero]
      exact hp _ (mem_erase.mpr ⟨heq,hj⟩) _ he

theorem Frame.interpolate (h : Frame F G K T) (w : ℕ → ℝ) :
    ∃ p : ℕ → ℝ, ∀ e ∈ used F K T, charge F G.toEnds p e = w e := by
  obtain ⟨p,hp⟩ := h.toDesign.interpolate w Subset.rfl
  obtain ⟨q,hq⟩ := h.indep (fun e => w e - charge F G.toEnds p e)
  refine ⟨fun j => p j + slice F.R q j,?_⟩
  intro e he
  rw [charge_add]
  rcases mem_used.mp he with ht|ht
  · obtain ⟨ha,hb⟩ := h.ends (h.sub ht)
    rw [Tree.charge_root q ha hb (h.ext _ ht),hq _ ht,add_sub_cancel]
  · obtain ⟨i,hi,hm⟩ := mem_links.mp ht
    rw [Tree.internal_root q (F.branch_sub hi) (h.between hi hm),add_zero,hp _ hi _ hm]

theorem Design.constant_below (h : Design F G K) (p : ℕ → ℝ)
    (hi : i ∈ F.I) (hz : ∀ j ∈ F.D i, j ∈ F.branch →
      ∀ e ∈ support K j, charge F G.toEnds p e = 0) :
    ∀ v ∈ F.D i, F.height p v = F.height p i := by
  apply F.down_induction (P:=fun i =>
    (∀ j ∈ F.D i, j ∈ F.branch → ∀ e ∈ support K j, charge F G.toEnds p e = 0) →
    ∀ v ∈ F.D i, F.height p v = F.height p i) _ i hi hz
  intro u hu ih zero v hv
  by_cases eq : v = u
  · rw [eq]
  obtain ⟨j,hj,hw⟩ := Tree.under hu hv eq
  have hb := Tree.mem_branch.mpr ⟨hu,fun hl =>
    notMem_empty j (by rw [←(Tree.mem_leaf.mp hl).2]; exact hj)⟩
  have down (a) (ha : a ∈ F.C u) := ih a ha fun i hi =>
    zero i ((mem_erase.mp (Tree.child_sub hu ha hi)).2)
  have eq_child := (h.lower hb).rigid p (by
    intro e he
    have ht := h.between hb he
    obtain ⟨ha,hb',ha',hb'',_⟩ := Tree.lower_edge hu ht
    have zz := Tree.internal_edge p hu ht
    rw [zero _ (F.self _ hu) hb e he,down _ ha _ ha',down _ hb' _ hb'',
      Tree.height_child p hu ha,Tree.height_child p hu hb'] at zz
    change p (F.child u (G.a e)) + p (F.child u (G.b e)) = 0
    linarith) j hj
  rw [down _ hj _ hw,Tree.height_child p hu hj,eq_child,add_zero]

end
end GM
