import Rank2.Forest.Span
import Rank2.Forest.RankOne

/-!
# Rank-one input checks in a changing row space

Only the pivot columns are needed when the current line agrees with
the reference. If it has changed, add the test of one reference row
of the current matrix for membership in the space. A failed test
determines two rows carrying a minor, without scanning the full block.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Space
open Matrix Internal

variable {I J U K : Type} [Field K] {Y : Matrix I J K} {M N : Matrix U J K}
    {a b : Matrix U Unit K} {p u l : U} {r : Matrix Unit J K}

def atRow (M : Matrix U J K) (p : U) : Matrix Unit J K :=
  M.submatrix (fun _ => p) id

def residual (b : Matrix U Unit K) (p : U) (M : Matrix U J K) :=
  b p () • M - b * atRow M p

def defect (a b : Matrix U Unit K) (p : U) :=
  b p () • a - a p () • b

omit [Field K] in
@[simp] theorem atRow_apply (M : Matrix U J K) (p : U) (i j) :
    atRow M p i j = M p j := rfl

@[simp] theorem residual_apply (b : Matrix U Unit K) (p : U) (M : Matrix U J K) (i j) :
    residual b p M i j = b p () * M i j - b i () * M p j := by
  simp [residual,mul_unit]

@[simp] theorem defect_apply (a b : Matrix U Unit K) (p : U) (i j) :
    defect a b p i j = b p () * a i j - a p () * b i j := rfl

theorem residual_zero (hp : b p () ≠ 0) :
    residual b p M = 0 ↔ ∃ r, M = b * r := by
  constructor
  · intro h
    refine ⟨(b p ())⁻¹ • atRow M p,?_⟩
    rw [Matrix.mul_smul,← sub_eq_zero.mp h,inv_smul_smul₀ hp]
  · rintro ⟨r,rfl⟩
    ext i j
    simp only [residual_apply,mul_unit,Matrix.zero_apply]
    ring

theorem residual_old (a b : Matrix U Unit K) (p : U) (r : Matrix Unit J K) :
    residual b p (a*r) = defect a b p * r := by
  ext i j
  rw [residual_apply,mul_unit,mul_unit,mul_unit,defect_apply]
  ring

theorem residual_sub (b : Matrix U Unit K) (p : U) (M N : Matrix U J K) :
    residual b p (M-N) = residual b p M - residual b p N := by
  ext i j
  simp only [residual_apply,Matrix.sub_apply]
  ring

theorem prod_row (a : Matrix U Unit K) (p : U) (r : Matrix Unit J K) :
    atRow (a*r) p = a p () • r := by
  ext ⟨⟩ j
  rw [atRow_apply,mul_unit,Matrix.smul_apply,smul_eq_mul]

variable [Fintype I]

theorem Spans.atRow (h : Spans Y M) (p : U) : Spans Y (Space.atRow M p) :=
  h.rows (fun _ => p)

theorem Spans.smul (h : Spans Y M) (x : K) : Spans Y (x • M) := by
  obtain ⟨D,rfl⟩ := h
  exact ⟨x • D, Matrix.smul_mul ..⟩

theorem Spans.unsmul {x : K} (h : Spans Y (x • M)) (hx : x ≠ 0) : Spans Y M := by
  simpa only [inv_smul_smul₀ hx] using h.smul x⁻¹

theorem Spans.residual (h : Spans Y M) (b : Matrix U Unit K) (p : U) :
    Spans Y (Space.residual b p M) :=
  (h.smul _).sub ((h.atRow p).left _)

theorem holds (h : Spans Y (M-a*r)) (hl : a l () ≠ 0) :
    Spans Y (atRow M l) ↔ Spans Y r := by
  have he := h.atRow l
  change Spans Y (atRow M l - atRow (a*r) l) at he
  rw [prod_row] at he
  constructor
  · intro hm
    have hh := hm.sub he
    rw [sub_sub_cancel] at hh
    exact hh.unsmul hl
  · intro hr
    simpa using he.add (hr.smul (a l ()))

theorem residual_spans_iff (h : Spans Y (M-a*r)) :
    Spans Y (residual b p M) ↔ defect a b p = 0 ∨ Spans Y r := by
  have he := h.residual b p
  rw [residual_sub,residual_old] at he
  constructor
  · intro hm
    by_cases hz : defect a b p = 0
    · exact Or.inl hz
    · right
      have hh := hm.sub he
      rw [sub_sub_cancel] at hh
      have hn : ∃ u, defect a b p u () ≠ 0 := by
        by_contra! hn
        exact hz (Matrix.ext fun i ⟨⟩ => hn i)
      obtain ⟨u,hu⟩ := hn
      have hrow := hh.atRow u
      rw [prod_row] at hrow
      exact hrow.unsmul hu
  · intro hv
    have hs : Spans Y (defect a b p * r) := by
      rcases hv with hz|hr
      · rw [hz,Matrix.zero_mul]; exact .zero _
      · exact hr.left _
    simpa using he.add hs

theorem row_nonzero (h : Spans Y (M-a*r)) (hl : a l () ≠ 0)
    (hne : ¬Spans Y (atRow M l)) (hu : defect a b p u () ≠ 0) :
    atRow (residual b p M) u ≠ 0 := by
  intro hz
  have he := h.residual b p
  rw [residual_sub,residual_old] at he
  have hs := he.atRow u
  change Spans Y (atRow (residual b p M) u - atRow (defect a b p * r) u) at hs
  rw [hz,zero_sub,prod_row,← neg_smul] at hs
  exact hne ((holds h hl).mpr (hs.unsmul (neg_ne_zero.mpr hu)))

theorem rank_test [DecidableEq I] {e : I → J} (hr : Reduced e Y)
    (h : Spans Y (M-a*r)) (hl : a l () ≠ 0) (hp : b p () ≠ 0) :
    (∃ r, M = b * r) ↔ (residual b p M).submatrix id e = 0 ∧
      (defect a b p = 0 ∨ (atRow M l).submatrix id e * Y = atRow M l) := by
  rw [← residual_zero hp,← hr.member,holds h hl,← residual_spans_iff h]
  constructor
  · intro hz
    rw [hz]
    exact ⟨rfl,.zero _⟩
  · rintro ⟨he,hs⟩
    exact (hr.zero hs).mp he

omit [Fintype I] in
theorem defect_zero (hp : b p () ≠ 0) :
    defect a b p = 0 ↔ ∃ c : K, a = c • b := by
  constructor
  · intro h
    refine ⟨(b p ())⁻¹ * a p (),?_⟩
    rw [← smul_smul,← sub_eq_zero.mp h,inv_smul_smul₀ hp]
  · rintro ⟨c,rfl⟩
    ext i ⟨⟩
    simp only [defect_apply,Matrix.smul_apply,smul_eq_mul,Matrix.zero_apply]
    ring

omit [Fintype I] in
theorem minor_of_row [Fintype J] {v : Matrix J Unit K} {j : J}
    (hu : atRow (residual (M*v) p M) u ≠ 0)
    (hj : M p j ≠ 0) :
    ∃ k, M p j * M u k - M u j * M p k ≠ 0 := by
  by_contra! hn
  have hm (k : J) : M u k = M u j / M p j * M p k := by
    rw [div_mul_eq_mul_div,eq_div_iff hj,mul_comm]
    exact sub_eq_zero.mp (hn k)
  have he : (M*v) u () = M u j / M p j * (M*v) p () := by
    rw [Matrix.mul_apply,Matrix.mul_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [hm k,mul_assoc]
  apply hu
  ext ⟨⟩ k
  rw [atRow_apply,residual_apply,he,hm k,Matrix.zero_apply]
  ring

omit [Fintype I] in
theorem minor_rows [Fintype J] {v : Matrix J Unit K}
    (hp : (M*v) p () ≠ 0) (hu : atRow (residual (M*v) p M) u ≠ 0) :
    ∃ j k, M p j * M u k - M u j * M p k ≠ 0 := by
  have h : ∃ j, M p j ≠ 0 := by
    by_contra! he
    exact hp (by simp [Matrix.mul_apply,he])
  obtain ⟨j,hj⟩ := h
  exact ⟨j,minor_of_row hu hj⟩

end Rank2.Forest.Space
