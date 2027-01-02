import NR53.UndoPrice

/-! The degree-zero and selected degree-two terms are determined
by the full expression even when two derivations perform the
internal corrections at different levels. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Wedge
open Matrix Finset Module Skew
variable {F I J : Type} [Field F] [DecidableEq I] [DecidableEq J]
  {p s : I → ℤ} {w b u d : ℤ} {x y z t : Ext F (I → F)}

theorem Exposure.focus_unique (a : Exposure p s w b x y) (c : Exposure p s w b x z)
    (j : I) : focus j y = focus j z := by
  have h := a.sub c
  rw [sub_self] at h
  have q := h.scalar.2
  rw [map_zero,ite_self] at q
  have e : response (coord F j) (y-z) = 0 := by
    ext i
    have v := ((h.cut_pair (priced_coord _ _ j)).cut_pair (priced_coord _ _ i)).scalar.2
    rw [map_zero,map_zero,map_zero,ite_self] at v
    exact v
  apply sub_eq_zero.mp
  rw [← map_sub,focus_def,q,e,map_zero,mul_zero,zero_smul,zero_add]

theorem focus_packet (j : I) (r : F) (v : I → F) : focus j (packet j r v) = packet j r v := by
  rw [packet,map_add,map_smul,focus_empty,focus_def,basisElt,response_pair,
      map_mul,vac_gen,zero_mul,zero_smul,zero_add]
  have y : coord F j (axis F j) = 1 := by simp [coord,axis]
  rw [y,one_smul,map_sub,map_smul,mul_sub,mul_smul_comm,gen_self,
      smul_zero,sub_zero]

theorem focus_fixed (j : I) (x : Ext F (I → F)) : focus j (focus j x) = focus j x :=
  focus_packet j (vac x) (response (coord F j) x)

variable [Fintype I] {B Z : Form F (I → F)} {a : ℤ} {j : I} {f g : I → F}

def exactForm (p : I → ℤ) (A : Form F (I → F)) :=
  matrixForm (tight_alt p A)

end NR53.Wedge
