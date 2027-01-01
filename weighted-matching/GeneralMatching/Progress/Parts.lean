import GeneralMatching.Progress.Barrier

/-! 劣加法性を分割とマッチングに沿って合算する。 -/
namespace GM
open Finset
noncomputable section
variable {g k : Ends} {T H V S U B E : Nodes} {v c : Nodes → ℤ} {D : ℕ → Nodes}
  {i j : ℕ}

theorem join_union (S U : Nodes) (D : ℕ → Nodes) :
    (S ∪ U).biUnion D = S.biUnion D ∪ U.biUnion D := by
  ext i
  simp only [mem_biUnion,mem_union]
  aesop

theorem join_disjoint (h : (B : Set ℕ).PairwiseDisjoint D) (hs : S ⊆ B) (hu : U ⊆ B)
    (dis : Disjoint S U) : Disjoint (S.biUnion D) (U.biUnion D) := by
  apply disjoint_left.mpr
  intro a ha hb
  obtain ⟨i,hi,hv⟩ := mem_biUnion.mp ha
  obtain ⟨j,hj,hw⟩ := mem_biUnion.mp hb
  exact disjoint_left.mp (h (hs hi) (hu hj) (fun eq => disjoint_left.mp dis hi (eq.symm ▸ hj))) hv hw

theorem piece_sub (h : (S : Set ℕ).PairwiseDisjoint D) {A : ℕ → Nodes} (sub : ∀ i ∈ S, A i ⊆ D i) :
    (S : Set ℕ).PairwiseDisjoint A :=
  fun _ hi _ hj ne => Disjoint.mono (sub _ hi) (sub _ hj) (h hi hj ne)

theorem piece_pair (h : (B : Set ℕ).PairwiseDisjoint D) (hi : i ∈ B) (hs : S ⊆ B)
    (hn : i ∉ S) : Disjoint (D i) (S.biUnion D) := by
  apply disjoint_left.mpr
  intro a ha hu
  obtain ⟨j,hj,hb⟩ := mem_biUnion.mp hu
  exact disjoint_left.mp (h hi (hs hj) (fun eq => hn (eq.symm ▸ hj))) ha hb

namespace Barrier
variable (h : Barrier g T H v)
include h

theorem pieces (sep : (S : Set ℕ).PairwiseDisjoint D) :
    v (S.biUnion D) ≤ ∑ i ∈ S, v (D i) := by
  induction S using Finset.induction_on with
  | empty => simp [h.empty]
  | @insert i S hi ih =>
    have sub := subset_insert i S
    rw [biUnion_insert,sum_insert hi]
    exact (h.split _ _ (piece_pair sep (mem_insert_self ..) sub hi)).trans
      (add_le_add le_rfl (ih fun _ ha _ hb => sep (sub ha) (sub hb)))

theorem sum (p : Parts V S D) : v V ≤ ∑ i ∈ S, v (D i) :=
  p.cover ▸ h.pieces p.sep

theorem pairs (price : ℕ → ℤ) (sep : (S : Set ℕ).PairwiseDisjoint D)
    (ok : Paired k E S)
    (local_bound : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → k.adj E i j → v (D i ∪ D j) ≤ price i + price j) :
    v (S.biUnion D) ≤ ∑ i ∈ S, price i := by
  obtain ⟨M,p,onM⟩ := ok
  rw [←p.sum]
  induction M generalizing S with
  | nil =>
    have eq : S = ∅ := by rw [←p.covers]; rfl
    rw [eq]; simp [h.empty]
  | cons e M ih =>
    obtain ⟨A,B,eq,dis,pa,pb⟩ := Pairs.split (l:=[e]) (k:=M) p
    have sq : A = {k.a e,k.b e} := by
      rw [←pa.covers]
      simp [Ends.vertices]
    subst A
    have ha := p.left List.mem_cons_self
    have hb := p.right List.mem_cons_self
    have small : B ⊆ S := eq.symm ▸ subset_union_right
    have tail := ih (fun _ hi _ hj => sep (small hi) (small hj))
      (fun i hi j hj => local_bound i (small hi) j (small hj)) pb
      (fun _ he => onM _ (List.mem_cons_of_mem _ he))
    have left := local_bound _ ha _ hb (p.out List.mem_cons_self)
      ⟨e,onM _ List.mem_cons_self,Or.inl ⟨rfl,rfl⟩⟩
    have ds := join_disjoint sep (eq.symm ▸ subset_union_left) small dis
    have ne := (List.nodup_cons.mp p.nodup).1
    rw [eq,join_union,List.toFinset_cons,sum_insert (by simpa using ne : e ∉ M.toFinset)]
    apply (h.split _ _ ds).trans
    rw [biUnion_insert,Finset.singleton_biUnion]
    exact add_le_add left tail

theorem matched (ok : Paired g T S) : v S ≤ 0 := by
  have p := h.pairs (fun _ => 0) (Parts.singleton S).sep ok (by
    intro i _ j _ ne he
    rw [singleton_union,add_zero]; exact h.pair _ _ ne he)
  rw [(Parts.singleton S).cover,sum_const_zero] at p
  exact p

theorem free (hi : i ∈ S) (rest : v (S.erase i) ≤ 0) : v S ≤ v {i} := by
  have e := h.split {i} (S.erase i) (by simp)
  rw [singleton_union,insert_erase hi] at e
  exact e.trans (add_le_of_nonpos_right rest)

theorem attach (hi : i ∈ S) (rest : v (S.erase i) ≤ 0) (hj : j ∉ S) (he : g.adj T i j) :
    v (insert j S) ≤ 0 := by
  have ne : i ≠ j := fun e => hj (e ▸ hi)
  have ds : Disjoint ({j,i} : Nodes) (S.erase i) := by simp [hj]
  have p := h.split _ _ ds
  rw [insert_union,singleton_union,insert_erase hi] at p
  exact p.trans (add_nonpos (h.pair _ _ ne.symm he.symm) rest)

end Barrier
end
end GM
