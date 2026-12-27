import GeneralMatching.Update.Rows

/-! 価格変更の実行可能性と、輸送へ渡す行リストの不等式の同値性。 -/
namespace GM.Move
open Finset Twin
noncomputable section
variable {F : Tree} {G : Network} {c y : ℕ → Money} {l : Clauses} {q : ℕ}

structure Size (F : Tree) (G : Network) (q : ℕ) : Prop where
  positive : 0 < q
  node : ∀ i ∈ F.I, 4*i+3 < q
  edge : ∀ e ∈ G.E, 4*e+3 < q
  room : 3*F.I.card + G.E.card ≤ q

namespace Rows

theorem ok {z : ℕ → Money} (h : Rows F G c y l) (eq : F.leaves = G.V) :
    Valid l z ↔ Shift F G c y (inc z) (dec F z) := by
  constructor
  · intro v
    constructor
    · intro i hi
      have le := v _ (h.root hi)
      apply twice_le.mp
      simpa only [eval_nonneg,bound_nonneg,←neg_add,neg_nonpos,add_zero] using le
    · intro i hi
      simpa only [eval_floor,bound_floor,neg_nonpos] using v _ (h.floor hi)
    · intro i hi
      simpa only [eval_cap,bound_cap] using v _ (h.cap hi)
    · intro e he
      obtain ⟨ha,hb⟩ := bounds_I eq (outside_sub F G he)
      rw [delta_eq z ha,delta_eq z hb]
      exact v _ (h.edge he)
  · intro s a ha
    rcases h.mem.mp ha with ⟨i,hi,rfl⟩|⟨i,hi,rfl⟩|⟨i,hi,rfl⟩|⟨e,he,rfl⟩
    · rw [eval_nonneg,bound_nonneg]; exact add_nonpos (neg_nonpos.mpr (s.inc _ hi))
        (neg_nonpos.mpr (s.inc _ hi))
    · rw [eval_floor,bound_floor]; exact neg_nonpos.mpr (s.dec _ hi)
    · rw [eval_cap,bound_cap]; exact s.cap _ hi
    · obtain ⟨ha,hb⟩ := bounds_I eq (outside_sub F G he)
      have t := s.limit _ he
      rw [delta_eq z ha,delta_eq z hb] at t
      exact t

theorem homogeneous {z : ℕ → ℝ} (h : Rows F G c y l) (eq : F.leaves = G.V)
    (v : ∀ a ∈ l, eval z a ≤ 0) :
    Shift F G 0 0 (inc z) (dec F z) := by
  constructor
  · intro i hi
    have le := v _ (h.root hi)
    rw [eval_nonneg] at le; linarith
  · intro i hi
    simpa only [eval_floor,neg_nonpos] using v _ (h.floor hi)
  · intro i hi
    simpa only [eval_cap,Pi.zero_apply] using v _ (h.cap hi)
  · intro e he
    obtain ⟨ha,hb⟩ := bounds_I eq (outside_sub F G he)
    rw [delta_eq z ha,delta_eq z hb]
    simp only [slack,Pi.zero_apply,charge,ite_self,sum_const_zero,sub_zero]
    exact v _ (h.edge he)

theorem safe (h : Rows F G c y l) (d : Dual F G c y) :
    ∀ a ∈ l, 0 ≤ toLex (bound a) := by
  intro a ha
  rcases h.mem.mp ha with ⟨i,_,rfl⟩|⟨i,_,rfl⟩|⟨i,hi,rfl⟩|⟨e,he,rfl⟩
  · exact le_rfl
  · exact le_rfl
  · exact d.sign _ hi
  · exact sub_nonneg.mpr (d.feasible _ (outside_sub F G he))

theorem indices (h : Rows F G c y l) (d : Dual F G c y) (s : Size F G q) :
    ∀ a ∈ l, a.1 < q ∧ (lhs a).1 < q ∧ (rhs a).1 < q ∧ lhs a ≠ Twin.flip (rhs a) := by
  intro a ha
  rcases h.mem.mp ha with ⟨i,hi,rfl⟩|⟨i,hi,rfl⟩|⟨i,hi,rfl⟩|⟨e,he,rfl⟩
  · have := s.node _ (F.roots hi)
    simp [nonneg,lhs,rhs,Twin.flip,minus,auxId]; omega
  · have := s.node _ hi
    have := above_small s.node hi
    have ht := Ne.symm (above_ne hi)
    simp [floorRow,lhs,rhs,Twin.flip,plus,minus,varId] at ht ⊢
    omega
  · have := s.node _ (F.branch_sub hi)
    have := above_small s.node (F.branch_sub hi)
    have ht := above_ne (F.branch_sub hi)
    simp [capRow,lhs,rhs,Twin.flip,plus,minus,varId] at ht ⊢
    omega
  · have em := outside_sub F G he
    have := s.edge _ em
    have := s.node _ (bounds_I d.vertices em).1
    have := s.node _ (bounds_I d.vertices em).2
    simp [edgeRow,lhs,rhs,Twin.flip,plus,varId]; omega

end Rows
end
end GM.Move
