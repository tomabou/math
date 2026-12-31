import Rank2.Internal.Solid

/-! Scalarity on a single moving site forces both endpoint factors
to compose to a scalar. With both factors invertible, the diagonal
block is also scalar. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Star
open Transfer Pencil
open Bridge (spike)
open scoped Matrix

variable {m : ℕ} {K : Type} [Field K] {i j k r : Fin m}
    {x ρ : Fin m → K} {p s t : K} {A S C : Mid m K}
    {M D E : Mat2 K} {V : Set (Fin m)}

def endpoint (A : Mid m K) (k i : Fin m) := block A k i * block A i k
def gain (A : Mid m K) (k i : Fin m) := diag (endpoint A k i)
def bias (A : Mid m K) (i : Fin m) := diag (block A i i)

structure Live (A : Mid m K) (k i : Fin m) : Prop where
  d : (block A i k).det ≠ 0
  e : (block A k i).det ≠ 0

structure Aligned (A : Mid m K) (k i : Fin m) : Prop extends Live A k i where
  first : Pure (endpoint A k i)
  second : Pure (block A i i)

theorem Aligned.gain_ne (h : Aligned A k i) : gain A k i ≠ 0 := by
  have hn : (endpoint A k i).det ≠ 0 := by
    rw [endpoint,Matrix.det_mul]; exact mul_ne_zero h.e h.d
  intro he
  apply hn
  conv_lhs => rw [h.first.eq]
  rw [show diag (endpoint A k i) = 0 from he,zero_smul,Matrix.det_zero]

theorem Aligned.direct (h : Aligned A k i) :
    block A k i * block A i k = gain A k i • 1 := h.first.eq

theorem Aligned.reversed (h : Aligned A k i) :
    block A i k * block A k i = gain A k i • 1 := by
  have he := mul_eq_one_comm.mp (show ((gain A k i)⁻¹ • block A k i) * block A i k = 1 by
    rw [Matrix.smul_mul,h.direct,inv_smul_smul₀ h.gain_ne])
  rw [Matrix.mul_smul] at he
  rw [← he,smul_inv_smul₀ h.gain_ne]

theorem center_scalar (h : Pure (E*D)) (h' : Pure (E*M*D))
    (he : E.det ≠ 0) (hd : D.det ≠ 0) : Pure M := by
  have hh : Pure ((E*D)⁻¹ * (E*M*D)) := h.inv.mul h'
  have hh' : Pure (D⁻¹ * M * D) := by
    rw [Matrix.mul_inv_rev] at hh
    simp only [← Matrix.mul_assoc] at hh
    rw [Matrix.mul_assoc D⁻¹ E⁻¹ E,Matrix.nonsing_inv_mul E (isUnit_iff_ne_zero.mpr he),
      Matrix.mul_one] at hh
    exact hh
  have he' := hh'.comm D
  rw [← Matrix.mul_assoc D,← Matrix.mul_assoc D,Matrix.mul_nonsing_inv D
    (isUnit_iff_ne_zero.mpr hd),Matrix.one_mul] at he'
  have hx := congrArg (fun N => N * D⁻¹) he'
  rw [Matrix.mul_assoc _ D D⁻¹,Matrix.mul_assoc M,Matrix.mul_nonsing_inv D
    (isUnit_iff_ne_zero.mpr hd),Matrix.mul_one,Matrix.mul_one] at hx
  exact hx ▸ hh'

theorem displaced (hs : Resolves A (scales (spike r t)) S) (i j : Fin m) :
    block (advance A S) i j =
      block A i j + block A i r * Site.little (block A r r) t * block A r j := by
  rw [Site.solve_eq hs,Site.lift,advance,block_eq,Matrix.mul_add,Matrix.add_mul,
    block_eq,block_eq,block_eq]
  simp only [block_eq,Matrix.mul_assoc]

theorem scalar_little (hr : regular M (Site.probe t))
    (hp : Pure (E*Site.little M t*D)) (ht : t ≠ 0) :
    Pure (E*D + t • (-(E*M.adjugate*D))) := by
  let X := 1-M*Site.probe t
  have hX : IsUnit X.det := (Matrix.isUnit_iff_isUnit_det _).mp hr
  have he : X.adjugate = X.det • X⁻¹ := by
    calc
      _ = X⁻¹ * (X * X.adjugate) := by
        rw [← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hX,Matrix.one_mul]
      _ = _ := by rw [Matrix.mul_adjugate,Matrix.mul_smul,Matrix.mul_one]
  have hh : X.adjugate = 1-t • M.adjugate := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [X,Site.probe,Matrix.adjugate_fin_two]
  have hs : X.det • Site.little M t = t • (1-t • M.adjugate) := by
    rw [← hh,he,Site.little,res,Site.probe,Matrix.smul_mul,Matrix.one_mul]
    exact smul_comm _ _ _
  have hu := hp.scale X.det
  rw [← Matrix.smul_mul,← Matrix.mul_smul,hs,Matrix.mul_smul,Matrix.smul_mul] at hu
  have hv := hu.cancel ht
  rw [Matrix.mul_sub,Matrix.mul_one,Matrix.mul_smul,Matrix.sub_mul,Matrix.smul_mul] at hv
  rw [smul_neg,← sub_eq_add_neg]
  exact hv

theorem Solid.single (hm : Many K) (hz : Solid A C ρ k V) (hi : i ∈ V) :
    Pure (endpoint A k i) ∧ Pure (-(block A k i * (block A i i).adjugate * block A i k)) := by
  have htest (t : K) (ht : t ≠ 0) (hv : Valid A C ρ i t) :
      Pure (endpoint A k i + t • (-(block A k i * (block A i i).adjugate * block A i k))) := by
    have hy := of_regular hv.1
    have hh := hz _ (inside_spike hi t) hv.2 _ hy
    rw [displaced hy] at hh
    exact scalar_little (Site.regular_iff.mp hv.1)
      (by simpa using hh.sub hz.pure) ht
  obtain ⟨t,s,ht,hs,hne,hv,hw⟩ := hm.moves A C ρ i
  exact pure_affine (htest _ ht hv) (htest _ hs hw) hne

theorem Solid.align (hm : Many K) (hz : Solid A C ρ k V) (hi : i ∈ V) (hl : Live A k i) :
    Aligned A k i := by
  obtain ⟨h,h'⟩ := hz.single hm hi
  have hs := center_scalar (M := (block A i i).adjugate) h (by simpa using h'.scale (-1)) hl.e hl.d
  have ht := hs.adj
  rw [adj_adj] at ht
  exact ⟨hl,h,ht⟩

end Rank2.Internal.Star
