import GeneralMatching.Marks.Model

/-! 印を全て捨てる実行可能解と規模の評価。 -/
namespace GM.Marks.Data
open WM Finset
open Directed (Arc demand)
noncomputable section
variable {m : Market} {r : Raw} {q L : ℕ} {u : ℕ → ℕ}

theorem charges_eq (h : Data m q L u r) (z : ℕ → ℝ) :
    demand (charges (payments L r)) z =
      (∑ i ∈ m.A, L * (z (srcA i)-z 0)) +
      ((∑ j ∈ m.D, L * (z 0-z (dstD j))) +
      ∑ i ∈ m.V, u i * (z (srcV i)-z 0)) := by
  rw [charges_value]
  simp only [payments,List.map_append,List.sum_append,List.map_map,h.left.sum,h.right.sum,
    h.marks.sum]
  rfl

theorem evaluate (h : Data m q L u r) (f : Arc → ℝ) :
    ∑ e ∈ (arcs r).toFinset, f e =
      (∑ i ∈ m.E, f (send (m.link i))) + ((∑ j ∈ m.D, f (fill j)) +
      ((∑ i ∈ m.V, f (keep (m.offer u i))) + ∑ i ∈ m.V, f (lose (m.offer u i)))) := by
  rw [List.sum_toFinset _ h.shape.nd]
  simp only [arcs,List.map_append,List.sum_append,List.map_map,h.pairs.sum,h.right.sum,h.marks.sum]
  rfl

theorem bounded (h : Data m q L u r) :
    Directed.Bounded (charges (payments L r)) (arcs r) := by
  intro z hz
  rw [h.charges_eq]
  obtain ⟨f,hf⟩ := m.feasible
  have pos j hj : z 0 ≤ z (dstD j) :=
    hz (fill j) (h.mem_arcs.mpr (.inr (.inl ⟨_,hj,rfl⟩)))
  have upper i (hi : i ∈ m.A) : z (srcA i) ≤ z (dstD (f i)) := by
    obtain ⟨e,he,a,b⟩ := hf.edge i hi
    rw [← b,← a]
    exact hz (send (m.link e)) (h.mem_arcs.mpr (.inl ⟨e,he,rfl⟩))
  have paid : ∑ i ∈ m.A, L * (z (srcA i)-z 0) ≤
      ∑ j ∈ m.D, L * (z (dstD j)-z 0) := by
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg hf.image_sub (fun j hj _ =>
      mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (pos j hj))))
    rw [sum_image hf.inj]
    exact sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (sub_le_sub (upper i hi) le_rfl) (Nat.cast_nonneg _)
  have back : ∑ j ∈ m.D, L * (z 0-z (dstD j)) = -(∑ j ∈ m.D, L * (z (dstD j)-z 0)) := by
    rw [←sum_neg_distrib]
    exact sum_congr rfl (fun _ _ => by ring)
  have unused : ∑ i ∈ m.V, u i * (z (srcV i)-z 0) ≤ 0 := by
    apply sum_nonpos
    intro i hi
    have le : z (srcV i) ≤ z 0 :=
      hz _ (h.mem_arcs.mpr (.inr (.inr (.inr ⟨i,hi,rfl⟩))))
    exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (sub_nonpos.mpr le)
  linarith

theorem ready (h : Data m q L u r) :
    Directed.Ready (size q) (charges (payments L r)) (arcs r) := by
  have int : Directed.Integral (charges (payments L r)) := by
    apply charges_integral
    intro i hi
    rcases h.mem_pay.mp hi with ⟨j,_,rfl⟩|⟨j,_,rfl⟩|⟨j,_,rfl⟩
    · exact ⟨L,by simp⟩
    · exact ⟨L,by simp⟩
    · exact ⟨u j,by simp⟩
  refine ⟨h.shape,by unfold size; omega,?_,?_,int.feasible h.bounded,?_,?_⟩
  · intro e he
    have bound (i) (hi : i ∈ payments L r) : i.1 < size q ∧ i.2.1 < size q := by
      rcases h.mem_pay.mp hi with ⟨j,hj,rfl⟩|⟨j,hj,rfl⟩|⟨j,hj,rfl⟩
      · have := h.ha _ hj; simp only [srcA,size]; omega
      · have := h.hd _ hj; simp only [dstD,size]; omega
      · have := h.hv _ hj; simp only [srcV,size]; omega
    obtain ⟨i,hi,rfl|rfl⟩ := charges_mem.mp he
    · exact (bound i hi).1
    · exact (bound i hi).2
  · rw [charges_size]
    have := h.pay_size; unfold size; omega
  · apply charges_cap (k:=q)
    · intro i hi
      rcases h.mem_pay.mp hi with ⟨j,hj,rfl⟩|⟨j,hj,rfl⟩|⟨j,hj,rfl⟩ <;>
        simp only [Nat.abs_cast,Nat.cast_le]
      · exact h.scale
      · exact h.scale
      · exact h.small _ hj
    · rw [sq]
      have := h.pay_size; unfold size
      exact Nat.mul_le_mul (by omega) (by omega)
  · apply Exists.intro (fun _ => 0)
    apply Exists.intro (fun _ => 0)
    constructor
    · intro e he
      rcases h.mem_arcs.mp (List.mem_toFinset.mp he) with
        ⟨i,_,rfl⟩|⟨i,_,rfl⟩|⟨i,_,rfl⟩|⟨i,_,rfl⟩ <;>
        norm_num [FlowLP.grad,Directed.first,wt,send,keep,fill,lose]
    · intro e he _
      rcases h.mem_arcs.mp (List.mem_toFinset.mp he) with
        ⟨i,_,rfl⟩|⟨i,_,rfl⟩|⟨i,_,rfl⟩|⟨i,_,rfl⟩ <;>
        simp [FlowLP.grad,Directed.second,wt,send,keep,fill,lose]

end
end GM.Marks.Data
