import Rank2.Large.Dictionary

/-! A column label occurs in at most one real slot. The column sets in
each basis are then a packing. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large.Paint

open Matrix Finset Submodule
variable {E I K : Type} [Field K] {n : ℕ}
  {A : Matrix I E K} {o : Owner n I E} {c : Fin n} {i : I}
  {X : Matrix (Slot n I) E K} {x y : E} {j k : Slot n I}
  {S : Finset E}

def Held (o : Owner n I E) (x : E) := ∃ j, o j = some x

structure Valid (S : Finset E) (o : Owner n I E) : Prop where
  sub : ∀ {j x}, o j = some x → x ∈ S
  inj : ∀ {j k x}, o j = some x → o k = some x → j = k

theorem blank (S : Finset E) (n : ℕ) (I : Type) :
    Valid S (fun _ : Slot n I => none) := by constructor <;> simp

variable [DecidableEq I]

theorem Valid.enter (h : Valid S o) (hs : x ∈ S) (hx : ¬Held o x) (j : Slot n I) :
    Valid S (enter o j x) := by
  constructor
  · intro i y hy
    rw [Paint.enter,Function.update_apply] at hy
    split at hy
    · cases hy; exact hs
    · exact h.sub hy
  · intro i k y hi hk
    rw [Paint.enter,Function.update_apply] at hi hk
    split at hi <;> split at hk
    · exact ‹i = j›.trans ‹k = j›.symm
    · cases hi; exact (hx ⟨k,hk⟩).elim
    · cases hk; exact (hx ⟨i,hi⟩).elim
    · exact h.inj hi hk

theorem held_enter (o : Owner n I E) (j : Slot n I) (x y : E) :
    Held (enter o j x) y ↔ y = x ∨ ∃ k ≠ j, o k = some y := by
  constructor
  · rintro ⟨k,hk⟩
    rw [enter,Function.update_apply] at hk
    split at hk
    · exact Or.inl (Option.some.inj hk).symm
    · exact Or.inr ⟨k,by assumption,hk⟩
  · rintro (rfl|⟨k,hk,e⟩)
    · exact ⟨j,by simp [enter]⟩
    · exact ⟨k,by simp [enter,hk,e]⟩

theorem Valid.shed (h : Valid S o) (hx : ¬Held o x) (hy : o j = some y) :
    ¬Held (Paint.enter o j x) y := by
  rw [held_enter]
  rintro (rfl|⟨k,hk,e⟩)
  · exact hx ⟨j,hy⟩
  · exact hk (h.inj e hy)

theorem basis_col (A : Matrix I E K) (he : o (c,i) = some x) :
    (basis A o c).col i = A.col x := by
  ext j
  simp [basis,Matrix.col_apply,he]

variable [Fintype I] [DecidableEq E] [Fintype E]

def sets (o : Owner n I E) (c : Fin n) := univ.filter (fun x => ∃ i, o (c,i) = some x)

omit [DecidableEq I] in
@[simp] theorem mem_sets : x ∈ sets o c ↔ ∃ i, o (c,i) = some x := by simp [sets]

omit [DecidableEq I] in
@[simp] theorem mem_used_sets : x ∈ used (sets o) ↔ Held o x := by
  rw [mem_used]
  simp only [mem_sets,Held,Prod.exists]

theorem Coordinates.good (h : Coordinates A o X) (c : Fin n) :
    (cols A).Good (sets o c) := by
  let T := sets o c
  choose f hf using fun x : T => mem_sets.mp x.2
  have hfi : Function.Injective f := fun x y e => Subtype.ext
    (Option.some.inj ((hf x).symm.trans (by rw [e,hf])))
  let B := basis A o c
  let Y := A.submatrix id ((↑) : T → E)
  have he : Y = B.submatrix id f := by
    ext i x
    exact congrFun (basis_col A (hf x)).symm i
  have hu : B⁻¹ * B = 1 := nonsing_inv_mul B ((isUnit_iff_isUnit_det _).mp (h.unit _))
  have hi : B⁻¹.submatrix f id * Y = 1 := by
    rw [he,← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id,hu]
    ext i j
    simp [Matrix.one_apply,hfi.eq_iff]
  have hr := rank_mul_le_right (B⁻¹.submatrix f id) Y
  rw [hi,rank_one,Fintype.card_coe] at hr
  exact ((cols A).size _).antisymm (hr.trans (cols_r A T).ge)

theorem Coordinates.pack (h : Coordinates A o X) (v : Valid S o) :
    Pack (cols A) S (sets o) := by
  refine ⟨?_,?_,h.good⟩
  · intro c x hx
    obtain ⟨i,hi⟩ := mem_sets.mp hx
    exact v.sub hi
  · intro c d hcd
    apply disjoint_left.mpr
    intro x hc hd
    obtain ⟨i,hi⟩ := mem_sets.mp hc
    obtain ⟨j,hj⟩ := mem_sets.mp hd
    exact hcd (congrArg Prod.fst (v.inj hi hj))

omit [Fintype E] [DecidableEq E] in
theorem Coordinates.col_span (h : Coordinates A o X) (c : Fin n) (x : E)
    (hs : ∀ i, X (c,i) x ≠ 0 → ∃ y ∈ S, o (c,i) = some y) :
    A.col x ∈ space A S := by
  have he : A.col x = basis A o c *ᵥ (block X c).col x := by
    rw [← col_mul_eq_mulVec_col,h.expand]
  rw [he,Matrix.mulVec_eq_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  change MulOpposite.op (X (c,i) x) • (basis A o c).col i ∈ _
  by_cases hz : X (c,i) x = 0
  · simp [hz]
  obtain ⟨y,hy,e⟩ := hs i hz
  have hm : MulOpposite.op (X (c,i) x) • A.col y = (X (c,i) x) • A.col y := by
    ext u
    exact mul_comm _ _
  rw [basis_col A e,hm]
  exact Submodule.smul_mem _ _ (subset_span ⟨y,hy,rfl⟩)

end Rank2.Large.Paint
