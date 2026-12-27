import GeneralMatching.Marks.Network

/-! 保存式を切断に適用する。所属ごとの容量と最適性の等号を同じ恒等式から得る。 -/
namespace GM.Marks
open WM Finset
open Directed (Arc)
noncomputable section

variable {m : Market} {r : Raw} {q L : ℕ} {u : ℕ → ℕ} {x : Arc → ℕ}

def saved (m : Market) (u : ℕ → ℕ) (x : Arc → ℕ) (i : ℕ) : ℕ :=
  if i ∈ m.V then x (keep (m.offer u i)) else 0

def indicator (J : Nodes) (i : ℕ) : ℝ := if i ∈ J then 1 else 0

theorem sum_indicator {S A : Nodes} (h : S ⊆ A) :
    ∑ i ∈ A, indicator S i = (S.card:ℝ) := by
  unfold indicator
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr h]
  simp

abbrev Bal (L : ℕ) (r : Raw) := Directed.Bal (charges (payments L r)) (arcs r)

theorem Data.balance (h : Data m q L u r) (bal : Bal L r x) (a b c : ℕ → ℝ) :
    (∑ i ∈ m.E, x (send (m.link i)) * (a (m.a i)-b (m.b i))) +
      ((∑ j ∈ m.D, x (fill j) * (0-b j)) +
      ((∑ i ∈ m.V, x (keep (m.offer u i)) * (c i-b (m.c i))) +
        ∑ i ∈ m.V, x (lose (m.offer u i)) * c i)) =
      L * (∑ i ∈ m.A, a i) + (L * (∑ j ∈ m.D, (0-b j)) + ∑ i ∈ m.V, u i * c i) := by
  let z (i : ℕ) : ℝ :=
    if i%4 = 1 then a (i/4) else if i%4 = 2 then b (i/4) else if i%4 = 3 then c (i/4) else 0
  have ha (i) : z (srcA i) = a i := by unfold z srcA; split_ifs <;> congr 1 <;> omega
  have hb (i) : z (dstD i) = b i := by unfold z dstD; split_ifs <;> congr 1 <;> omega
  have hc (i) : z (srcV i) = c i := by unfold z srcV; split_ifs <;> congr 1 <;> omega
  have hz : z 0 = 0 := by simp [z]
  have eq := bal z
  rw [FlowLP.cost,h.evaluate,h.charges_eq] at eq
  simp only [FlowLP.grad,send,Market.link,Market.offer,fill,keep,lose,src,dst,ha,hb,hc,hz,
    sub_zero,←mul_sum] at eq
  exact eq

theorem Data.at_vertex (h : Data m q L u r) (bal : Bal L r x) (i : ℕ) (hi : i ∈ m.V) :
    saved m u x i + x (lose (m.offer u i)) = u i := by
  have eq := h.balance bal (fun _ => 0) (fun _ => 0) (indicator {i})
  simp only [indicator,mem_singleton,sub_zero,mul_zero,sum_const_zero,
    mul_ite,mul_one,sum_ite_eq',hi,if_true,zero_add] at eq
  rw [saved,if_pos hi]
  exact_mod_cast eq

theorem Data.cut (h : Data m q L u r) (bal : Bal L r x) {S J : Nodes}
    (hs : S ⊆ m.A) (hj : J ⊆ m.D) :
    (∑ i ∈ m.E, x (send (m.link i)) * (indicator S (m.a i)-indicator J (m.b i))) +
      (L:ℝ)*J.card =
      ((∑ j ∈ J, bundle m (saved m u x) j : ℕ):ℝ) + L*S.card +
      ∑ j ∈ m.D, x (fill j) * indicator J j := by
  have eq := h.balance bal (indicator S) (indicator J) (fun _ => 0)
  have hv : ∑ i ∈ m.V, x (keep (m.offer u i)) * indicator J (m.c i) =
      ((∑ j ∈ J, bundle m (saved m u x) j : ℕ):ℝ) := by
    rw [bundle_sum,Nat.cast_sum,sum_filter]
    refine sum_congr rfl fun i hi => ?_
    simp [indicator,saved,hi]
  simp only [sum_indicator hs,zero_sub,sum_neg_distrib,mul_neg,hv,sum_indicator hj,
    mul_zero,sum_const_zero,add_zero] at eq
  linarith

theorem Data.room (h : Data m q L u r) (bal : Bal L r x) :
    Room m.A m.D m.R L (bundle m (saved m u x)) := by
  intro S hs J hj tr
  have nonpos : ∑ i ∈ m.E, x (send (m.link i)) *
      (indicator S (m.a i)-indicator J (m.b i)) ≤ 0 := by
    apply sum_nonpos
    intro i hi
    refine mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (sub_nonpos.mpr ?_)
    have link : m.R (m.a i) (m.b i) := ⟨i,hi,rfl,rfl⟩
    by_cases a : m.a i ∈ S
    · simp [indicator,a,tr _ a _ (m.links i hi).2 link]
    · unfold indicator; rw [if_neg a]; split <;> simp
  have nonneg : 0 ≤ ∑ j ∈ m.D, x (fill j) * indicator J j := by
    apply sum_nonneg
    intro j _
    apply mul_nonneg (Nat.cast_nonneg _)
    unfold indicator; split <;> simp
  have short := h.cut bal hs hj
  have : ((∑ j ∈ J, bundle m (saved m u x) j : ℕ):ℝ) + L*S.card ≤ (L:ℝ)*J.card := by
    linarith only [short,nonpos,nonneg]
  exact_mod_cast this

end
end GM.Marks
