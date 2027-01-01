import GeneralMatching.Progress.Parts

/-! 閉路の複数の子が接続を受けるときの損失。各追加の子について高々一。 -/
namespace GM.Barrier
open Finset
noncomputable section
variable {g k : Ends} {T H E A B S U : Nodes} {v : Nodes → ℤ} {i j : ℕ}
    (h : Barrier g T H v)
include h

theorem bridge (dis : Disjoint A B) (hi : i ∈ A) (hj : j ∈ B) (he : g.adj T i j)
    (pa : v (A.erase i) ≤ 0) (pb : v (B.erase j) ≤ 0) : v (A∪B) ≤ 0 := by
  have hn : j ∉ A := fun ht => disjoint_left.mp dis ht hj
  have sep : Disjoint (insert j A) (B.erase j) := disjoint_insert_left.mpr
    ⟨notMem_erase _ _,Disjoint.mono_right (erase_subset ..) dis⟩
  have e := (h.split _ _ sep).trans (add_nonpos (h.attach hi pa hn he) pb)
  rwa [insert_union,←union_insert,insert_erase hj] at e

theorem remove (sub : U ⊆ S) (hi : i ∈ U) (p : Paired k E (S.erase i))
    (edge : ∀ a ∈ S \ U, ∀ b ∈ S \ U, a ≠ b → k.adj E a b → v {a,b} ≤ 0) :
    v (S \ U) + 1 ≤ U.card := by
  let D := fun a => if a ∈ U then (∅ : Nodes) else {a}
  let c := fun a => if a ∈ U then (1:ℤ) else 0
  have dis : ((S.erase i : Nodes) : Set ℕ).PairwiseDisjoint D :=
    piece_sub (Parts.singleton _).sep fun a _ => by unfold D; split; exact empty_subset _; exact Subset.rfl
  have le := h.pairs c dis p (by
    intro a ha b hb ne he
    have as := (mem_erase.mp ha).2
    have bs := (mem_erase.mp hb).2
    by_cases x : a ∈ U <;> by_cases y : b ∈ U
    · simp [D,c,x,y,h.empty]
    · simpa [D,c,x,y] using h.point b
    · simpa [D,c,x,y] using h.point a
    · simp only [D,c,if_neg x,if_neg y,singleton_union,add_zero]
      exact edge a (mem_sdiff.mpr ⟨as,x⟩) b (mem_sdiff.mpr ⟨bs,y⟩) ne he)
  have left : (S.erase i).biUnion D = S \ U := by
    ext a
    rw [mem_biUnion,mem_sdiff]
    constructor
    · rintro ⟨b,hb,he⟩
      unfold D at he
      split at he
      · exact (notMem_empty _ he).elim
      · obtain rfl := mem_singleton.mp he
        exact ⟨(mem_erase.mp hb).2,‹_›⟩
    · intro ha
      exact ⟨a,mem_erase.mpr ⟨fun e => ha.2 (e.symm ▸ hi),ha.1⟩,by simp [D,ha.2]⟩
  have eq : ∑ j ∈ S, c j = (U.card:ℤ) := by
    simp only [c,sum_boole,filter_mem_eq_inter,inter_eq_right.mpr sub]
  have r := sum_erase_add S c (sub hi)
  rw [eq,show c i = 1 from if_pos hi] at r
  rw [left] at le
  omega

end
end GM.Barrier
