import GeneralMatching.Progress.Inside

/-! 旧解の各辺で、取り外したときの未被覆数を負担できることを合算する。 -/
namespace GM
open Finset
noncomputable section
variable {S V W H P Q Z U B E T : Nodes} {D : ℕ → Nodes} {g k : Ends}
  {i j : ℕ} {ν : Nodes → ℤ}

def unit (S : Nodes) (i : ℕ) : ℤ := if i ∈ S then 1 else 0
def due (P Q : Nodes) (i : ℕ) := unit Q i - unit P i
def onlyPart (Z : Nodes) (D : ℕ → Nodes) (i : ℕ) := if i ∈ Z then D i else ∅

theorem unit_sum_eq (S U : Nodes) : ∑ i ∈ S, unit U i = ((S ∩ U).card:ℤ) := by
  simp only [unit,sum_boole,filter_mem_eq_inter]

theorem unit_sum (su : U ⊆ S) : ∑ i ∈ S, unit U i = (U.card:ℤ) := by
  rw [unit_sum_eq,inter_eq_right.mpr su]

theorem due_sum (hp : P ⊆ S) (hq : Q ⊆ S) :
    ∑ i ∈ S, due P Q i = (Q.card:ℤ) - P.card := by
  unfold due; rw [sum_sub_distrib,unit_sum hq,unit_sum hp]

theorem only_union (sub : Z ⊆ S) (D : ℕ → Nodes) : S.biUnion (onlyPart Z D) = Z.biUnion D := by
  ext v
  simp only [mem_biUnion]
  constructor
  · rintro ⟨i,_,h⟩
    unfold onlyPart at h; split at h
    · exact ⟨i,‹_›,h⟩
    · exact (notMem_empty _ h).elim
  · rintro ⟨i,hi,h⟩
    exact ⟨i,sub hi,by rw [onlyPart,if_pos hi]; exact h⟩

namespace Barrier
variable (h : Barrier g T H ν)
include h

theorem bill (sep : (S : Set ℕ).PairwiseDisjoint D) (sub : U ⊆ S)
    (old : Paired k E (S\U)) (c : ℕ → ℤ)
    (unpaid : ∀ i ∈ U, ν (D i) ≤ c i + 1 - unit W i)
    (pair : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → k.adj E i j → ν (D i ∪ D j) ≤ c i + c j) :
    ν (S.biUnion D) + (U∩W).card ≤ (∑ i ∈ S, c i) + U.card := by
  have part : Parts (S.biUnion D) S D := ⟨rfl,sep⟩
  obtain ⟨eq,ds⟩ := part.separate sub
  have v := h.split _ _ ds
  rw [←eq] at v
  have un := (h.sum (part.of_subset sub)).trans (sum_le_sum unpaid)
  rw [sum_sub_distrib,unit_sum_eq,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one] at un
  have pd := h.pairs c (part.of_subset (I:=S\U) sdiff_subset).sep old
    (fun i hi j hj => pair i (mem_sdiff.mp hi).1 j (mem_sdiff.mp hj).1)
  have st := sum_sdiff (f:=c) sub
  omega

theorem bill_three (p : P ⊆ S) (q : Q ⊆ S) (dis : Disjoint P Q) (z : Z = S \ (P∪Q))
    (un : U ⊆ S) (hit : W ⊆ Z)
    (old : Paired k E (S\U)) (sep : (S : Set ℕ).PairwiseDisjoint D)
    (press : ∀ i ∈ P, ∀ j ∈ S, i ≠ j → k.adj E i j → j ∈ Q)
    (single : ∀ i ∈ Z, ν (D i) ≤ 1)
    (free : ∀ i ∈ W, ν (D i) ≤ 0)
    (pair : ∀ i ∈ Z, ∀ j ∈ Z, i ≠ j → k.adj E i j → ν (D i ∪ D j) ≤ 0) :
    ν (Z.biUnion D) + (U ∩ (Q ∪ W)).card + P.card ≤ (U.card:ℤ) + Q.card := by
  have zsub : Z ⊆ S := z ▸ sdiff_subset
  have classif (i) (hi : i ∈ S) : i ∈ Z ↔ i ∉ P ∧ i ∉ Q := by
    rw [z,mem_sdiff,mem_union,not_or,and_iff_right hi]
  have clean (i) (hi : i ∈ P) : i ∉ Q := fun hq => disjoint_left.mp dis hi hq
  have sp : (S : Set ℕ).PairwiseDisjoint (onlyPart Z D) := piece_sub sep fun i _ => by
    unfold onlyPart; split
    · exact Subset.rfl
    · exact empty_subset _
  have u (i) (hi : i ∈ U) :
      ν (onlyPart Z D i) ≤ due P Q i + 1 - unit (Q ∪ W) i := by
    have hz := classif i (un hi)
    have hw : i ∈ W → i ∈ Z := fun t => hit t
    by_cases v : i ∈ Z
    · obtain ⟨a,b⟩ := hz.mp v
      by_cases w : i ∈ W
      · simpa [onlyPart,v,due,unit,w,a,b] using free _ w
      · simpa [onlyPart,v,due,unit,w,a,b] using single _ v
    · have nw : i ∉ W := fun e => v (hw e)
      rw [onlyPart,if_neg v,h.empty]
      simp only [due,unit,mem_union]; split_ifs <;> first | decide | tauto
  have caseP (i) (hp : i ∈ P) (j) (hq : j ∈ Q) :
      ν (onlyPart Z D i ∪ onlyPart Z D j) ≤ due P Q i + due P Q j := by
    have ni : i ∉ Z := fun v => ((classif _ (p hp)).mp v).1 hp
    have nj : j ∉ Z := fun v => ((classif _ (q hq)).mp v).2 hq
    have njp : j ∉ P := fun t => clean _ t hq
    simp [onlyPart,ni,nj,h.empty,due,unit,hp,hq,njp,clean i hp]
  have pairs (i) (hi : i ∈ S) (j) (hj : j ∈ S) (ne : i ≠ j) (e : k.adj E i j) :
      ν (onlyPart Z D i ∪ onlyPart Z D j) ≤ due P Q i + due P Q j := by
    by_cases ip : i ∈ P
    · exact caseP i ip j (press i ip j hj ne e)
    by_cases jp : j ∈ P
    · rw [union_comm,add_comm]; exact caseP j jp i (press j jp i hi ne.symm e.symm)
    by_cases iq : i ∈ Q <;> by_cases jq : j ∈ Q
    · simp [onlyPart,classif i hi,classif j hj,ip,jp,iq,jq,h.empty,due,unit]
    · simpa [onlyPart,classif i hi,classif j hj,ip,jp,iq,jq,due,unit]
        using single j ((classif _ hj).mpr ⟨jp,jq⟩)
    · simpa [onlyPart,classif i hi,classif j hj,ip,jp,iq,jq,due,unit]
        using single i ((classif _ hi).mpr ⟨ip,iq⟩)
    · simpa [onlyPart,classif i hi,classif j hj,ip,jp,iq,jq,due,unit]
        using pair i ((classif _ hi).mpr ⟨ip,iq⟩) j ((classif _ hj).mpr ⟨jp,jq⟩) ne e
  have out := h.bill sp un old _ u pairs
  rw [only_union zsub,due_sum p q] at out
  omega

end Barrier
end
end GM
