import NR53.RankTwo

/-! P.4.2. Feedback identities for the response of a family of pairs.
Here B is the negative of the matrix of physical contacts. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Skew
open Matrix Finset

section
variable {F I : Type} [Field F] [Fintype I] [DecidableEq I]
  {B L D : Matrix I I F}

def M (B L : Matrix I I F) := (1-L*B)⁻¹
def P (B L : Matrix I I F) := B * M B L
def w (B L : Matrix I I F) (c : I → F) := M B L *ᵥ L *ᵥ c
def y (B L : Matrix I I F) (c : I → F) := c + B *ᵥ w B L c

structure Good (B L : Matrix I I F) : Prop where
  form : Alt B
  localAlt : Alt L
  ok : Regular (1-L*B)

theorem init (a : Alt B) : Good B 0 := by
  refine ⟨a,Alt.zero,?_⟩
  rw [regular_iff]; simp

theorem Regular.left_inv (h : Regular L) : L⁻¹*L = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (regular_iff.mp h))

theorem Regular.right_inv (h : Regular L) : L*L⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (regular_iff.mp h))

theorem Regular.inv (h : Regular L) : Regular L⁻¹ := by
  intro x q
  calc
    x = L *ᵥ L⁻¹ *ᵥ x := by rw [mulVec_mulVec,h.right_inv,one_mulVec]
    _ = 0 := by rw [q,mulVec_zero]

namespace Good
variable (g : Good B L)
include g

theorem mreg : Regular (M B L) := g.ok.inv

theorem unique {c u : I → F} (eq : u = L *ᵥ (c+B *ᵥ u)) : u = w B L c := by
  apply g.ok.inject
  have h : (1-L*B)*M B L = 1 := g.ok.right_inv
  rw [w,mulVec_mulVec _ (1-L*B) (M B L),h,one_mulVec,sub_mulVec,one_mulVec,← mulVec_mulVec]
  rw [mulVec_add] at eq
  exact sub_eq_of_eq_add eq

theorem expand : M B L = 1+L*P B L := by
  have h : (1-L*B)*M B L = 1 := g.ok.right_inv
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc] at h
  exact sub_eq_iff_eq_add.mp h

theorem response (c : I → F) : w B L c = L *ᵥ y B L c := by
  have h : (1-L*B) *ᵥ w B L c = L *ᵥ c := by
    unfold w M
    rw [mulVec_mulVec,g.ok.right_inv,one_mulVec]
  rw [sub_mulVec,one_mulVec,← mulVec_mulVec] at h
  rw [y,mulVec_add]
  exact sub_eq_iff_eq_add.mp h

theorem altP : Alt (P B L) := by
  intro x
  obtain ⟨z,rfl⟩ := g.ok.surj x
  unfold P M
  rw [← mulVec_mulVec,mulVec_mulVec z (1-L*B)⁻¹ _,g.ok.left_inv,one_mulVec,sub_mulVec,one_mulVec,
    ← mulVec_mulVec,sub_dotProduct,g.form z,dotProduct_comm _ (B *ᵥ z),g.localAlt _,sub_zero]

theorem dual : (M B L)ᵀ = 1 + P B L * L := by
  rw [g.expand,transpose_add,transpose_one,transpose_mul,g.altP.transpose,
    g.localAlt.transpose,Matrix.neg_mul,Matrix.mul_neg,neg_neg]

theorem input (c : I → F) : y B L c = (M B L)ᵀ *ᵥ c := by
  rw [g.dual,add_mulVec,one_mulVec,P,← mulVec_mulVec,← mulVec_mulVec]
  rfl

theorem orthogonal (c : I → F) : c ⬝ᵥ w B L c = 0 := by
  have h := g.localAlt (y B L c)
  rw [← g.response,y,add_dotProduct,dotProduct_comm (B *ᵥ _),g.form _,add_zero] at h
  exact h

theorem factor (D : Matrix I I F) :
    1-(L+D)*B = (1-D*P B L)*(1-L*B) := by
  have h : M B L * (1-L*B) = 1 := g.ok.left_inv
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,P,Matrix.mul_assoc B _ _,h,
    Matrix.mul_one,Matrix.add_mul,sub_add_eq_sub_sub]

end Good

end

/-! Exact changes along a single candidate direction. The free
parameter a is the change *after* resolving the two affected axes.
Only 1+a*b=0 is excluded. -/
section
variable {F I : Type} [Field F] [Fintype I] [DecidableEq I]
  {B L J R : Matrix I I F} {b a t : F}

theorem Regular.of_right (e : L*R = 1) : Regular L := by
  rw [regular_iff]
  exact isUnit_of_mul_isUnit_left (show IsUnit (L*R) by rw [e]; exact isUnit_one)

theorem loop_right (e : J*R*J = b • J) (z : t*(1+a*b) = a) :
    (1-(t • J)*R)*(1+a • (J*R)) = 1 := by
  have q : J*R*(J*R) = b • (J*R) := by
    rw [← Matrix.mul_assoc,e,Matrix.smul_mul]
  rw [mul_add,mul_one,← mul_assoc] at z
  rw [Matrix.smul_mul,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_add,
    Matrix.mul_one,Matrix.smul_mul,Matrix.mul_smul,q,
    smul_smul,smul_smul,← add_smul,z,add_sub_cancel_right]

theorem Good.fundamental (g : Good B L) (c : I → F) :
    (1-L*B) *ᵥ w B L c = L *ᵥ c := by
  unfold w M
  rw [mulVec_mulVec,g.ok.right_inv,one_mulVec]

theorem Good.difference (g : Good B L) {D} (h : Good B (L+D)) (c : I → F) :
    w B (L+D) c - w B L c = M B (L+D) *ᵥ D *ᵥ y B L c := by
  have eq : (1-(L+D)*B)*M B (L+D) = 1 := h.ok.right_inv
  apply h.ok.inject
  rw [mulVec_mulVec _ _ (M B (L+D)),eq,one_mulVec,mulVec_sub,h.fundamental,
    Matrix.add_mul,sub_add_eq_sub_sub,sub_mulVec,g.fundamental,add_mulVec,
    ← mulVec_mulVec,y,mulVec_add]
  abel

theorem Good.shift (g : Good B L) (j : Alt J)
    (e : J*P B L*J = b • J) (z : t*(1+a*b) = a) :
    Good B (L+t • J) ∧
    M B (L+t • J) = M B L + a • (M B L*J*P B L) ∧
    P B (L+t • J) = P B L + a • (P B L*J*P B L) ∧
    ∀ c, w B (L+t • J) c = w B L c + a • (M B L *ᵥ J *ᵥ y B L c) ∧
      y B (L+t • J) c = y B L c + a • (P B L *ᵥ J *ᵥ y B L c) := by
  have q : (1-L*B)*M B L = 1 := g.ok.right_inv
  have r : (1-(L+t • J)*B) * (M B L*(1+a • (J*P B L))) = 1 := by
    rw [g.factor,Matrix.mul_assoc,← Matrix.mul_assoc (1-L*B),q,Matrix.one_mul]
    exact loop_right e z
  have h : Good B (L+t • J) := ⟨g.form,g.localAlt.add (j.smul _),Regular.of_right r⟩
  have m : M B (L+t • J) = M B L + a • (M B L*J*P B L) := by
    rw [M,Matrix.inv_eq_right_inv r,Matrix.mul_add,Matrix.mul_one,Matrix.mul_smul,
      Matrix.mul_assoc]
  refine ⟨h,m,?_,fun c => ?_⟩
  · change B * M B (L+t • J) = _
    rw [m,Matrix.mul_add,Matrix.mul_smul,← Matrix.mul_assoc,← Matrix.mul_assoc]; rfl
  · have v : M B (L+t • J) * (t • J) = a • (M B L*J) := by
      have scale : M B L*J + (a*b) • (M B L*J) = (1+a*b) • (M B L*J) := by
        rw [add_smul,one_smul]
      rw [m,Matrix.mul_smul,Matrix.add_mul,Matrix.smul_mul,
        Matrix.mul_assoc (M B L) J (P B L),Matrix.mul_assoc (M B L) _ J,e,
        Matrix.mul_smul,smul_smul,scale,smul_smul,z]
    have w' := g.difference h c
    rw [mulVec_mulVec _ _ (t • J),v,smul_mulVec,← mulVec_mulVec,
      sub_eq_iff_eq_add'] at w'
    refine ⟨w',?_⟩
    rw [y,w',mulVec_add,mulVec_smul,← add_assoc,P,← mulVec_mulVec]
    rfl

end

end NR53.Skew
