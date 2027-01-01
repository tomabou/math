import FastLDMI.Star.Base

/-!
# Linear response in a family of alternating pencils

This is a system of identities over an arbitrary field F. The two
parameters in the inverse equation are alternating, including in
characteristic two.
-/
open LDMI Matrix Finset
open scoped Matrix
namespace FastLDMI.Star

structure System (V F : Type) [Fintype V] [DecidableEq V] [Field F] where
  hub : V → V
  fixed : ∀ i, hub (hub i) = hub i
  B : Square V F
  alt : Alt B
  z : V → F
  c : V → F
  M : Square V F
  left : (1 - pencil hub z * B) * M = 1
  right : M * (1 - pencil hub z * B) = 1

namespace System
variable {V F : Type} [Fintype V] [DecidableEq V] [Field F] (S : System V F)

def L := pencil S.hub S.z
def P := S.B * S.M
def Q := S.M * S.L
def w := S.Q *ᵥ S.c
def y := S.Mᵀ *ᵥ S.c
def r (i : V) := J F S.hub i *ᵥ S.y

theorem altL : Alt S.L := pencil_alt ..

theorem M_expand : S.M = 1 + S.L * S.P := by
  have i := S.left
  rw [sub_mul,one_mul,Matrix.mul_assoc,sub_eq_iff_eq_add] at i
  exact i

theorem M_vec (v : V → F) :
    S.M *ᵥ v = v + S.L *ᵥ S.P *ᵥ v := by
  rw [S.M_expand,add_mulVec,one_mulVec,mulVec_mulVec]

theorem P_vec (v : V → F) : S.P *ᵥ v = S.B *ᵥ S.M *ᵥ v := by
  rw [mulVec_mulVec]; rfl

theorem altP : Alt S.P := by
  apply alt_of_quad
  intro v
  have e := alternating S.alt (S.M *ᵥ v)
  rw [← S.P_vec,S.M_vec,add_dotProduct,dotProduct_comm (_ *ᵥ _),alternating S.altL,
    add_zero] at e
  exact e

theorem MT_expand : S.Mᵀ = 1 + S.P * S.L := by
  rw [S.M_expand,transpose_add,transpose_one,transpose_mul,transposed S.altP,
    transposed S.altL,neg_mul_neg]

theorem Q_expand : S.Q = S.L + S.L * S.P * S.L := by
  rw [Q,S.M_expand,add_mul,one_mul]

theorem altQ : Alt S.Q := by
  refine alt_of_quad fun v => ?_
  rw [S.Q_expand,add_mulVec,dotProduct_add,alternating S.altL,zero_add,Matrix.mul_assoc,
    ← mulVec_mulVec,← mulVec_mulVec,alternate S.altL, dotProduct_comm,alternating S.altP,neg_zero]

theorem Q_transpose : S.Q = S.L * S.Mᵀ := by
  rw [S.Q_expand,S.MT_expand,mul_add,mul_one,Matrix.mul_assoc]

theorem y_vec : S.y = S.c + S.B *ᵥ S.w := by
  rw [y,S.MT_expand,add_mulVec,one_mulVec,← mulVec_mulVec,S.P_vec,w,Q,← mulVec_mulVec]

theorem w_vec : S.w = S.L *ᵥ S.y := by
  rw [w,S.Q_transpose,y,mulVec_mulVec]

theorem annihilate : S.c ⬝ᵥ S.w = 0 := alternating S.altQ _

theorem rsum : S.w = ∑ i, S.z i • S.r i := by
  rw [S.w_vec]; exact pencil_vec ..

theorem unique {x v : V → F} (h : x = v + S.L *ᵥ S.B *ᵥ x) :
    x = S.M *ᵥ v := by
  have e : (1 - S.L*S.B) *ᵥ x = v := by
    rw [sub_mulVec,one_mulVec,← mulVec_mulVec]
    exact sub_eq_of_eq_add h
  rw [← e,mulVec_mulVec]
  rw [show S.M * (1-S.L*S.B) = 1 from S.right,one_mulVec]

end System
end FastLDMI.Star
