import Rank2.Forest.ExposureMature

/-! Reading pivot and error information without division, before
checking the local equations on the current chart. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Expose
open Internal Internal.Cut Pencil Transfer
open scoped Classical Matrix

variable {m n d : ℕ} {K L : Type} [Field K] [Field L]
    {i j k l x r y u v t : Fin m}
    {a : Left m K} {b : Right m K} {C S : Mid m K}
    {J : Finset (Fin m)} {w : Fin m → K} {s : Slot m}

variable {a₀ : Left m K} {b₀ : Right m K} {C₀ : Mid m K}
    {E : Mat2 K}


theorem pivot_iff : Pivot a C b x r ↔ (gate a C b x r).det ≠ 0 :=
  ⟨fun h => Matrix.det_ne_zero_of_left_inverse h,
    fun h => Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h)⟩

theorem Pivot.remaining (h : Pivot a C b x r) (u t) :
    remainder a C b x r u t = (raw a C b x r).det •
      (raw a C b u t - raw a C b u r * (raw a C b x r)⁻¹ * raw a C b x t) := by
  have hn : (raw a C b x r).det ≠ 0 := pivot_iff.mp h
  have he : (raw a C b x r).adjugate = (raw a C b x r).det • (raw a C b x r)⁻¹ := by
    rw [Matrix.inv_def,Ring.inverse_eq_inv,smul_smul,mul_inv_cancel₀ hn,one_smul]
  change (raw a C b x r).det • raw a C b u t -
    raw a C b u r * (raw a C b x r).adjugate * raw a C b x t = _
  rw [he,smul_sub,Matrix.mul_smul,Matrix.smul_mul]

theorem Pivot.vanish (h : Pivot a C b x r) :
    remainder a C b x r u t = 0 ↔ Fault a C b x r u t 0 := by
  have hn : (raw a C b x r).det ≠ 0 := pivot_iff.mp h
  have he : pad (0 : Mat2 K) = 0 := by
    ext i j
    cases i <;> cases j <;> rfl
  rw [h.remaining,smul_eq_zero_iff_right hn,Fault,he]

theorem Fault.core_eq (h : Fault a C b x r u t E) (hp : Pivot a C b x r) :
    core a C b x r u t = (raw a C b x r).det • E := by
  unfold Fault at h
  rw [core,hp.remaining,h]
  rfl

theorem Keeps.pivot (h : Keeps a₀ C₀ b₀ a C b) (hp : Pivot a₀ C₀ b₀ x r) :
    Pivot a C b x r := pivot_iff.mpr (h (s := .pivot x r) (pivot_iff.mp hp))

theorem Keeps.reflected (h : Keeps a₀ C₀ b₀ a C b) (hp : Pivot a₀ C₀ b₀ x r)
    (hf : Fault a C b x r u t 0) : Fault a₀ C₀ b₀ x r u t 0 := by
  have he := (h.pivot hp).vanish.mpr hf
  apply hp.vanish.mp
  ext i j
  by_contra hn
  exact h (s := .fault x r u t i j) hn (congrFun (congrFun he i) j)

theorem Mature.edge (h : Mature a₀ C₀ b₀ a C b)
    (he : Rect.normal a₀ C₀ b₀ i j 1 0 ≠ 0) : Rect.normal a C b i j 1 0 ≠ 0 := by
  rw [←h.plateau.hit]; rw [←h.base.hit] at he
  exact h.keeps (s := .edge i j) he

theorem Mature.defect (h : Mature a₀ C₀ b₀ a C b)
    (he : defect (Rect.normal a₀ C₀ b₀) i j ≠ 0) : defect (Rect.normal a C b) i j ≠ 0 := by
  obtain ⟨p,q,hp⟩ := (Plain.mark_iff (h.base.local_.framed h.base.active) h.base.local_ i j).mp he
  have e := h.plateau
  exact (Plain.mark_iff (e.local_.framed e.active) e.local_ i j).mpr
    ⟨p,q,h.keeps (s := .mark i j p q) hp⟩

end Rank2.Expose

