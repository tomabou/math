import GeneralMatching.Directed.Level

/-! 実数の競合解も含めた辞書式最適性。負循環なしから価格の存在を得る。 -/
namespace GM.Directed
open WM Finset
open WM.Flow (Changes effect)
open FlowLP (grad cost Prices Balanced Tight CutCap)
noncomputable section

def Realizable (d : Changes) (l : Arcs) :=
  ∃ y : Arc → ℝ, (∀ e ∈ l, 0 ≤ y e) ∧
    ∀ z, ∑ e ∈ l.toFinset, y e * (z (src e) - z (dst e)) = demand d z

theorem Realizable.bounded {l : Arcs} {d : Changes} (h : Realizable d l) : Bounded d l := by
  obtain ⟨y,nn,bal⟩ := h
  intro z hz
  rw [← bal z]
  exact sum_nonpos (fun i hi => mul_nonpos_of_nonneg_of_nonpos
    (nn i (List.mem_toFinset.mp hi)) (sub_nonpos.mpr (hz i (List.mem_toFinset.mp hi))))

def NoNegative (l : Arcs) :=
  ∀ C ⊆ l.toFinset, Difference.Closed src dst C →
    0 ≤ ∑ i ∈ C, first i ∧ ((∑ i ∈ C, first i) = 0 → 0 ≤ ∑ i ∈ C, second i)

def amount (d : Changes) := (d.map fun a => max a.2 0).sum

structure Input (q : ℕ) (d : Changes) (l : Arcs) : Prop extends Shape q l where
  pos : 0 < q
  vertices : ∀ a ∈ d, a.1 < q
  size : d.length ≤ q
  integers : Integral d
  possible : Realizable d l
  volume : amount d ≤ (q:ℝ)^2
  cycles : NoNegative l

variable {q : ℕ} {l : Arcs} {d : Changes} {x : Arc → ℕ}

theorem NoNegative.prices (h : NoNegative l) :
    ∃ p r, Prices src dst l.toFinset first second p r := by
  rcases Difference.alternative src dst first l.toFinset with ⟨p,hp⟩|⟨C,hs,hc,hn⟩
  · rcases Difference.alternative src dst second (Tight src dst l.toFinset first p) with
      ⟨r,hr⟩|⟨C,hs,hc,hn⟩
    · exact ⟨p,r,hp,fun i hi ht => hr i (mem_filter.mpr ⟨hi,ht⟩)⟩
    · have zero : ∑ i ∈ C, first i = 0 := by
        exact (sum_congr rfl (fun i hi => ((mem_filter.mp (hs hi)).2).symm)).trans (hc p)
      exact (hn.not_ge ((h C (hs.trans (filter_subset _ _)) hc).2 zero)).elim
  · exact (hn.not_ge (h C hs hc).1).elim

theorem cap_of_amount {U : ℕ} (h : amount d ≤ U) : CutCap (demand d) U := by
  intro z hz
  apply le_trans _ h
  clear h
  induction d with
  | nil => exact le_rfl
  | cons e d ih =>
    change z e.1*e.2 + demand d z ≤ max e.2 0 + amount d
    refine add_le_add ?_ ih
    rcases hz e.1 with he|he <;> simp [he]

theorem Input.ready (h : Input q d l) : Ready q d l :=
  ⟨h.toShape,h.pos,h.vertices,h.size,h.integers.feasible h.possible.bounded,
    cap_of_amount (by push_cast; exact h.volume),h.cycles.prices⟩

def Expenses (l : Arcs) (y : Arc → ℝ) : Weight :=
  (∑ i ∈ l.toFinset, y i * first i, ∑ i ∈ l.toFinset, y i * second i)

def Admissible (d : Changes) (l : Arcs) (y : Arc → ℝ) :=
  (∀ i ∈ l, 0 ≤ y i) ∧ ∀ z, ∑ i ∈ l.toFinset, y i * grad src dst z i = demand d z

variable {p : Price} {y : Arc → ℝ}

theorem weak (feas : Feasible l p) (hy : Admissible d l y) :
    toLex (revenue d p) ≤ toLex (Expenses l y) := by
  let a := fun v => (p v).1
  let b := fun v => (p v).2
  have hz := as_prices feas
  have nn (i) (hi : i ∈ l.toFinset) : 0 ≤ y i := hy.1 _ (List.mem_toFinset.mp hi)
  have le : demand d a ≤ ∑ i ∈ l.toFinset, y i * first i :=
    (hy.2 a).symm.trans_le (sum_le_sum (fun i hi =>
      mul_le_mul_of_nonneg_left (hz.first i hi) (nn i hi)))
  apply Prod.Lex.le_iff.mpr
  rcases le.lt_or_eq with lt|eq
  · exact .inl lt
  right
  refine ⟨eq,?_⟩
  have zero : ∑ i ∈ l.toFinset, y i * (first i - grad src dst a i) = 0 := by
    simp only [mul_sub,sum_sub_distrib,hy.2 a,eq,sub_self]
  have each := (sum_eq_zero_iff_of_nonneg fun i hi =>
    mul_nonneg (nn i hi) (sub_nonneg.mpr (hz.first i hi))).mp zero
  apply (hy.2 b).symm.trans_le
  refine sum_le_sum fun i hi => ?_
  rcases mul_eq_zero.mp (each i hi) with z|h
  · simp [z]
  · exact mul_le_mul_of_nonneg_left (hz.second i hi (sub_eq_zero.mp h).symm) (nn i hi)

theorem strong (bal : Bal d l x) (ht : TightOn l x p) :
    Expenses l (fun i => x i) = revenue d p := by
  exact Prod.ext
    ((FlowLP.cost_eq (p:=fun i => (p i).1)
      (fun i hi nz => congrArg Prod.fst (ht i (List.mem_toFinset.mp hi) nz).symm)).trans (bal _))
    ((FlowLP.cost_eq (p:=fun i => (p i).2)
      (fun i hi nz => congrArg Prod.snd (ht i (List.mem_toFinset.mp hi) nz).symm)).trans (bal _))

end
end GM.Directed
