import Rank2.Internal.Drive
import Rank2.Internal.Twins

/-! Scalar matrices, involution and a small interpolation test.
All cancellations below are valid in characteristic two. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Star
open Cut Transfer Pencil
open scoped Matrix

variable {m : ℕ} {K L : Type} [Field K] [Field L] {i j k : Fin m} {W : Cells m K}
    {A B C M N : Mat2 K} {a b c d x y : K}

def Pure (M : Mat2 K) : Prop := ∃ z : K, M = z • 1

def diag (M : Mat2 K) : K := M 0 0

theorem pure_smul (c : K) : Pure (c • (1 : Mat2 K)) := ⟨c,rfl⟩

theorem pure_zero : Pure (0 : Mat2 K) := ⟨0,by rw [zero_smul]⟩
theorem pure_one : Pure (1 : Mat2 K) := ⟨1,by rw [one_smul]⟩

theorem Pure.eq (h : Pure M) : M = diag M • 1 := by
  obtain ⟨z,rfl⟩ := h
  simp [diag]

theorem Pure.add (h : Pure M) (g : Pure N) : Pure (M+N) := by
  obtain ⟨u,rfl⟩ := h; obtain ⟨v,rfl⟩ := g
  exact ⟨u+v,(add_smul ..).symm⟩

theorem Pure.sub (h : Pure M) (g : Pure N) : Pure (M-N) := by
  obtain ⟨u,rfl⟩ := h; obtain ⟨v,rfl⟩ := g
  exact ⟨u-v,(sub_smul ..).symm⟩

theorem Pure.scale (h : Pure M) (c : K) : Pure (c • M) := by
  obtain ⟨u,rfl⟩ := h
  exact ⟨c*u,smul_smul ..⟩

theorem Pure.cancel (h : Pure (c • M)) (hc : c ≠ 0) : Pure M := by
  have hf := h.scale c⁻¹
  rw [inv_smul_smul₀ hc] at hf
  exact hf

theorem Pure.mul (h : Pure M) (g : Pure N) : Pure (M*N) := by
  obtain ⟨u,rfl⟩ := h; rw [Matrix.smul_mul,Matrix.one_mul]; exact g.scale _

theorem Pure.comm (h : Pure M) (N : Mat2 K) : M*N = N*M := by
  obtain ⟨u,rfl⟩ := h
  rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one]

theorem Pure.inv (h : Pure M) : Pure M⁻¹ := by
  obtain ⟨u,rfl⟩ := h
  by_cases hu : u = 0
  · subst u; rw [zero_smul,Matrix.inv_zero]; exact pure_zero
  let : Invertible u := invertibleOfNonzero hu
  exact ⟨u⁻¹,by rw [Matrix.inv_smul] <;> simp⟩

theorem Pure.map (h : Pure M) (f : K →+* L) : Pure (M.map f) := by
  obtain ⟨u,rfl⟩ := h
  refine ⟨f u,?_⟩
  ext i j; by_cases e : i = j <;> simp [e]

theorem pure_iff : Pure M ↔ M 0 1 = 0 ∧ M 1 0 = 0 ∧ M 1 1 = M 0 0 := by
  constructor
  · rintro ⟨u,rfl⟩; simp
  rintro ⟨h₁,h₂,h₃⟩
  refine ⟨M 0 0,?_⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [h₁,h₂,h₃]

theorem Pure.skew (h : Pure M) (x : K) : Star.skew M x = 0 := by
  obtain ⟨u,rfl⟩ := h; simp [Star.skew]

theorem pure_of_skew (ha : skew M a = 0) (hb : skew M b = 0) (hc : skew M c = 0)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) : Pure M := by
  unfold skew at ha hb hc
  have e : M 0 1 = 0 := by
    apply (mul_eq_zero.mp (show ((a-b)*(a-c)*(b-c)) * M 0 1 = 0 from ?_)).resolve_left
      (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hab) (sub_ne_zero.mpr hac)) (sub_ne_zero.mpr hbc))
    linear_combination (c-b) * ha + (a-c) * hb + (b-a) * hc
  have d : M 1 1 - M 0 0 = 0 := by
    rw [e] at ha hb
    apply (mul_eq_zero.mp (show (a-b)*(M 1 1 - M 0 0) = 0 from ?_)).resolve_left
      (sub_ne_zero.mpr hab)
    linear_combination ha - hb
  rw [e,d] at ha
  exact pure_iff.mpr ⟨e,by simpa using ha,sub_eq_zero.mp d⟩

theorem pure_affine (h : Pure (M + a • N)) (g : Pure (M + b • N)) (hab : a ≠ b) :
    Pure M ∧ Pure N := by
  have ht := h.sub g
  rw [add_sub_add_left_eq_sub,← sub_smul] at ht
  have hu := ht.cancel (sub_ne_zero.mpr hab)
  exact ⟨by simpa using h.sub (hu.scale a),hu⟩

theorem total_adj (M : Mat2 K) : M + M.adjugate = M.trace • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two,Matrix.trace_fin_two,add_comm]

theorem adj_adj (M : Mat2 K) : M.adjugate.adjugate = M := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two]

theorem adj_eq (M : Mat2 K) : M.adjugate = M.trace • 1 - M :=
  eq_sub_of_add_eq' (total_adj _)

theorem adj_scalar (a : K) : (a • (1 : Mat2 K)).adjugate = a • 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two]

theorem Pure.adj (h : Pure M) : Pure M.adjugate := by
  obtain ⟨a,rfl⟩ := h; rw [adj_scalar]; exact pure_smul _

theorem mirror_of_pure (hs : Pure (M+N)) (hp : Pure (M*N)) (h : ¬ Pure M) :
    N = M.adjugate := by
  obtain ⟨c,he⟩ := hs
  have hf : N - M.adjugate = (c-M.trace) • 1 := by
    rw [adj_eq,sub_smul,← he]
    abel
  have hg := hp.sub (show Pure (M*M.adjugate) by rw [Matrix.mul_adjugate]; exact pure_smul _)
  rw [← Matrix.mul_sub,hf,Matrix.mul_smul,Matrix.mul_one] at hg
  have hk : c - M.trace = 0 := by
    by_contra hn; exact h (hg.cancel hn)
  rw [hk,zero_smul] at hf
  exact sub_eq_zero.mp hf

end Rank2.Internal.Star
