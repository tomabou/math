import Rank2.Large.ChartGrow

/-! Recomputing local pivots within the allowed coordinates. Zero
masking the unused rows preserves the desired shape, so all panels
can be held in the same-sized wires. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large
open Matrix Submodule Module Finset Elim
variable {E I K : Type} [Field K] [Fintype E] [Fintype I] [DecidableEq E]
    {P : Matrix E E K} {V : Submodule K (E → K)} {J D : Finset E}
    {A : Matrix E I K} {Q : Matrix I E K} {r : ℕ}

def allow (D : Finset E) (A : Matrix E I K) :=
  Matrix.of fun i j => if i ∈ D then A i j else 0

omit [Fintype E] [Fintype I] in
theorem allow_yes {i : E} (hi : i ∈ D) (A : Matrix E I K) (j : I) :
    allow D A i j = A i j := ite_eq_left hi

omit [Fintype E] [Fintype I] in
theorem allow_no {i : E} (hi : i ∉ D) (A : Matrix E I K) (j : I) :
    allow D A i j = 0 := ite_eq_right hi

theorem allow_subset (hp : Pivot (allow D A) r Q) : pinSet Qᵀ ⊆ D := by
  obtain ⟨f,u,h⟩ := hp
  intro i hi
  obtain ⟨j,rfl⟩ := (pinSet_iff h.transpose i).mp hi
  by_contra he
  have ht := h.onRow j (f j)
  simp [Matrix.mul_apply,allow_no he] at ht

theorem allow_lift (hs : Seen D A.mulVecLin.range)
    (hp : Pivot (allow D A) r Q) : Pivot A r Q := by
  have hu := allow_subset hp
  have hq : Q * allow D A = Q*A := by
    ext i j
    rw [Matrix.mul_apply,Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : k ∈ D
    · rw [allow_yes hk]
    have hv : Qᵀ.row k = 0 := by
      by_contra hn; exact hk (hu ((mem_pinSet _ _).mpr hn))
    have he : Q i k = 0 := congrFun hv i
    rw [he,zero_mul,zero_mul]
  obtain ⟨f,u,h⟩ := hp
  have ht (j : Fin r) : f j ∈ D := hu ((pinSet_iff h.transpose _).mpr ⟨j,rfl⟩)
  refine ⟨f,u,h.offRow,h.offCol,?_,?_⟩
  · rw [← h.onRows]
    ext i j
    simp only [Matrix.submatrix_apply,Matrix.mul_apply,allow_yes (ht i)]
  · apply hs.eq
    · rw [Matrix.mul_assoc]
      exact fun j => mul_range _ _ (cols_range j)
    · exact fun i => cols_range i
    · have hh := h.exact
      rw [Matrix.mul_assoc,hq] at hh
      rw [axes_mul,axes_mul,Matrix.mul_assoc]
      ext i j
      have he := congrFun (congrFun hh i.val) j
      simpa only [Matrix.submatrix_apply,id_eq,Matrix.mul_apply,allow_yes i.2] using he

theorem Chart.complement (h : Chart P J V) :
    (1 - P).mulVecLin.range = V := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    rw [mulVecLin_apply,Matrix.sub_mulVec,Matrix.one_mulVec]
    exact h.carry _
  · intro x hx
    refine ⟨x,?_⟩
    rw [mulVecLin_apply,Matrix.sub_mulVec,Matrix.one_mulVec,h.kills _ hx,sub_zero]

theorem Chart.replace (h : Chart P J V) (hs : Seen D V)
    {Q : Matrix E E K} (hp : Pivot (allow D (1-P)) r Q) :
    pinSet Qᵀ ⊆ D ∧ Chart (1 - (1-P)*Q) (pinSet Qᵀ) V := by
  have he := pin_chart (allow_lift (A := 1-P) (h.complement.symm ▸ hs) hp)
  rw [h.complement] at he
  exact ⟨allow_subset hp,he⟩

end Rank2.Large
