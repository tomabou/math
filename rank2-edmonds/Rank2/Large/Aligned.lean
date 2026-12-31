import Rank2.Large.Indexed

/-! Grouping by the joint projected direction. An original line
cannot be split, and every active class has at most one label per
colour. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large
open Matrix Submodule Finset Module

variable {X T C U I J K : Type} [Field K]
  {l : ℕ} {k : Keys X U l} {M : Marking X T C} {S : Finset X}
  {L : Matrix I T K} {A Y Y' : C × Bool → Matrix U T K}
  {x y z : X}

def Collinear (M : Marking X T C) (Y : C × Bool → Matrix U T K) (x y : X) :=
  ∃ a : K, a ≠ 0 ∧ ∀ i, (Y i).col (M.tag x) = a • (Y i).col (M.tag y)

namespace Collinear

theorem refl (M : Marking X T C) (Y : C × Bool → Matrix U T K) (x : X) :
    Collinear M Y x x :=
  ⟨1,one_ne_zero,fun _ => (one_smul _ _).symm⟩

theorem symm (h : Collinear M Y x y) : Collinear M Y y x := by
  obtain ⟨a,ha,h⟩ := h
  exact ⟨a⁻¹,inv_ne_zero ha,fun i => by rw [h,inv_smul_smul₀ ha]⟩

theorem trans (h : Collinear M Y x y) (h' : Collinear M Y y z) :
    Collinear M Y x z := by
  obtain ⟨a,ha,h⟩ := h
  obtain ⟨b,hb,h'⟩ := h'
  exact ⟨a*b,mul_ne_zero ha hb,fun i => by rw [h,h',mul_smul]⟩

theorem preserve [Fintype U] (h : Collinear M Y x y)
    (hh : ∀ i, ∃ D : Matrix U U K, Y' i = D * Y i) : Collinear M Y' x y := by
  obtain ⟨a,ha,h⟩ := h
  refine ⟨a,ha,?_⟩
  intro i
  obtain ⟨D,hD⟩ := hh i
  rw [hD,col_mul_eq_mulVec_col,col_mul_eq_mulVec_col,h,Matrix.mulVec_smul]

end Collinear

variable [DecidableEq U]
namespace Identifies

theorem anchor (h : Identifies k M S Y) (hx : x ∈ S) (b : Bool) :
    Y (M.colour x,b) (k.key b x) (M.tag x) = 1 := by
  have he := congrFun (h x hx b) (k.key b x)
  exact he.trans (Matrix.one_apply_eq _)

theorem left_nonzero [Fintype I] (h : Identifies k M S Y)
    (hl : ∀ i, ∃ D : Matrix U I K, Y i = D * L) (hx : x ∈ S) :
    L.col (M.tag x) ≠ 0 := by
  intro he
  have hu := h.anchor hx false
  obtain ⟨D,hD⟩ := hl (M.colour x,false)
  have hz : (Y (M.colour x,false)).col (M.tag x) = 0 := by
    rw [hD,col_mul_eq_mulVec_col,he,Matrix.mulVec_zero]
  exact zero_ne_one ((congrFun hz (k.key false x)).symm.trans hu)

theorem at_key (h : Identifies k M S Y) (hy : y ∈ S) (he : Collinear M Y x y)
    (b : Bool) (i : U) :
    Y (M.colour y,b) i (M.tag x) ≠ 0 ↔ i = k.key b y := by
  obtain ⟨a,ha,he⟩ := he
  have hh := he (M.colour y,b)
  rw [h _ hy] at hh
  change (Y _).col (M.tag x) i ≠ 0 ↔ _
  rw [hh,Pi.smul_apply,smul_eq_mul, show (1 : Matrix U U K).col (k.key b y) i =
      (1 : Matrix U U K) i (k.key b y) from rfl,Matrix.one_apply]
  by_cases hx : i = k.key b y <;> simp [hx,ha]

theorem unique (h : Identifies k M S Y) (hx : x ∈ S) (hy : y ∈ S)
    (he : Collinear M Y x y) (hc : M.colour x = M.colour y) : x = y := by
  have ht (b : Bool) : k.key b x = k.key b y := by
    apply (h.at_key hy he b _).mp
    rw [← hc,h.anchor hx]; exact one_ne_zero
  exact k.both (ht false) (ht true)

def ratio (k : Keys X U l) (M : Marking X T C) (Y : C × Bool → Matrix U T K)
    (x y : X) := Y (M.colour y,false) (k.key false y) (M.tag x)

theorem compare (h : Identifies k M S Y) (hx : x ∈ S) (hy : y ∈ S) :
    Collinear M Y x y ↔ ∀ i u, Y i u (M.tag x) = ratio k M Y x y * Y i u (M.tag y) := by
  constructor
  · rintro ⟨a,ha,he⟩
    have hh : ratio k M Y x y = a := by
      change (Y _).col (M.tag x) _ = a
      rw [he,Pi.smul_apply,smul_eq_mul]
      exact (congrArg (a * ·) (h.anchor hy false)).trans (mul_one _)
    exact fun i u => hh.symm ▸ congrFun (he i) u
  · intro he
    refine ⟨_,?_,fun i => funext (he i)⟩
    intro hz
    have ht := he (M.colour x,false) (k.key false x)
    rw [hz,zero_mul,h.anchor hx] at ht
    exact one_ne_zero ht

end Identifies

theorem collinear_of_pair [Fintype I] [Fintype J] (A : Matrix I J K)
    {i j : J} (hi : A.col i ≠ 0) (hj : A.col j ≠ 0) (hr : A.rank ≤ 1) :
    ∃ a : K, a ≠ 0 ∧ A.col i = a • A.col j := by
  have h₁ : K ∙ A.col j ≤ A.mulVecLin.range := by
    rw [span_singleton_le_iff_mem]
    exact cols_range j
  have h₂ : finrank K (K ∙ A.col j) = 1 := finrank_span_singleton hj
  have h₃ := Submodule.finrank_mono h₁
  change finrank K A.mulVecLin.range ≤ 1 at hr
  have he := eq_of_le_of_finrank_eq h₁ (by omega)
  have hi' : A.col i ∈ K ∙ A.col j := by rw [he]; exact cols_range i
  obtain ⟨a,ha⟩ := mem_span_singleton.mp hi'
  exact ⟨a,fun hz => hi (ha.symm.trans (by simp [hz])),ha.symm⟩

omit [DecidableEq U] in
theorem collinear_via [Fintype I] (hl : ∀ i, ∃ D : Matrix U I K, Y i = D * L)
    {a : K} (ha : a ≠ 0) (he : L.col (M.tag x) = a • L.col (M.tag y)) :
    Collinear M Y x y := by
  refine ⟨a,ha,?_⟩
  intro i
  obtain ⟨D,hD⟩ := hl i
  rw [hD,col_mul_eq_mulVec_col,col_mul_eq_mulVec_col,he,Matrix.mulVec_smul]

end Rank2.Large
