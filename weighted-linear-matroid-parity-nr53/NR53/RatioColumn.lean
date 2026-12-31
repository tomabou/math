import NR53.PortList

/-! P.13.3. The outer test occupies the first row here. Its inverse
column has first entry zero. The remaining column is the uniquely
normalized vector, including the empty coefficient. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Cofactor
open Matrix Finset Module Skew Wedge
variable {F I J U : Type} [Field F] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {H : Matrix I I F} {b : I → F} {x : I → F}

def column (H : Matrix I I F) (b : I → F) : I → F :=
  fun i => (border H b)⁻¹ (some i) none

theorem normalized (a : Alt H) (h : Regular (border H b)) :
    KernelLine H (column H b) ∧ b ⬝ᵥ column H b = 1 := by
  obtain ⟨y,k,e⟩ := h.line a
  have p : border H b *ᵥ Skew.cons 0 y = axis F none := by
    rw [action,e,k.kill,zero_smul,sub_zero]
    ext (_|i) <;> simp [axis]
  have m := congrArg (fun v => (border H b)⁻¹ *ᵥ v) p
  rw [mulVec_mulVec,nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp
    (regular_iff.mp h)),one_mulVec] at m
  have z : column H b = y := by
    ext i
    change _ = Skew.cons 0 y (some i)
    rw [m]
    exact (dot_axis ((border H b)⁻¹ (some i)) none).symm
  rw [z]
  exact ⟨k,e⟩

omit [DecidableEq I] in
theorem same_line {y : I → F} (v : b ⬝ᵥ x = 1)
    (k : ∀ c, c ⬝ᵥ x = 0 → c ⬝ᵥ y = 0) : y = (b ⬝ᵥ y) • x := by
  apply Skew.dual_eq
  intro z
  have e := k (z-(z ⬝ᵥ x) • b) (by rw [sub_dotProduct,smul_dotProduct,v,smul_eq_mul,
    mul_one,sub_self])
  rw [sub_dotProduct,smul_dotProduct,smul_eq_mul] at e
  rw [dotProduct_smul,smul_eq_mul,mul_comm]
  exact sub_eq_zero.mp e

theorem ratio (a : Alt H) (h : Regular (border H b))
    (f : ∀ c, Regular (border H c) ↔ c ⬝ᵥ x ≠ 0) :
    b ⬝ᵥ x ≠ 0 ∧ x = (b ⬝ᵥ x) • column H b := by
  obtain ⟨q,v⟩ := normalized a h
  refine ⟨(f _).mp h,same_line v ?_⟩
  intro c e
  by_contra u
  exact (q.test a).mp ((f c).mpr u) e

def read (d : I → F) (y : Ext F (I → F)) :=
  Skew.cons (vac y) (response (dotProductEquiv F I d) y)

theorem read_sample (d z : I → F) (q : F) (y : Ext F (I → F)) :
    Skew.cons q z ⬝ᵥ read d y =
      sample (dotProductEquiv F I d) (dotProductEquiv F I z) q y := by
  rw [read,dot_cons,dot_read,sample,sample,zero_mul,zero_add]

theorem read_ratio (A : Form F (I → F)) (d z : I → F)
    {l : List I} (u : l.Nodup) (h : ∀ i, i ∈ l)
    (v : Test (A.table (axis F)) d z 0) :
    let y := read d (A.C (word F (axis F) l))
    Skew.cons 0 z ⬝ᵥ y ≠ 0 ∧
      y = (Skew.cons 0 z ⬝ᵥ y) • column (border (A.table (axis F)) d) (Skew.cons 0 z) := by
  apply ratio ((A.table_alt _).border d) v
  intro c
  obtain ⟨q,k,rfl⟩ := Skew.split c
  have p (r : I → F) : (dotProductEquiv F I r) ∘ axis F = r :=
    funext (fun i => dot_axis _ _)
  rw [read_sample,Form.test _ _ _ _ _ u h,p,p]
  exact Iff.rfl

end NR53.Cofactor
