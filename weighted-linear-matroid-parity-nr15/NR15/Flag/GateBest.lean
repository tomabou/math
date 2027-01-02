import NR15.Flag.GateAdjust
import NR15.Flag.GateRun

/-! The same highest successful side choice realizes every dependent
inherited output. It suffices to know the best nonzero stem slope,
independently of the omitted heavy arms. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Pf.Tag.Setting
open NR53 NR53.Wedge NR53.Skew Module NR15.Tier.Tree Finset
open scoped Classical
variable {F N C H J : Type} [Field F] [DecidableEq N] [Fintype N] [Fintype C]
  {o : C → H} {stem : H → N} {v : C → N → F}
  {start : Dual F (N → F)} {hub : N} {arm : J → N → F}
  {A : Wedge.Form F (N → F)} {U W : Submodule F (N → F)}
  {i j : J} {x y z : N → F} {b : F}


variable {B : Set J} {p : H} {a : Choice o}

def Top (A : Wedge.Form F (N → F)) (start : Dual F (N → F))
    (hub : N) (o : C → H) (stem : H → N) (v : C → N → F)
    (better : Choice o → Choice o → Prop) (a : Choice o) :=
  Heavy.slope A start hub (used stem v a) ≠ 0 ∧
    ∀ t, better t a → Heavy.slope A start hub (used stem v t) = 0

namespace Uniform
variable {better : Choice o → Choice o → Prop}
    (w : Uniform o stem v start hub A U x y b)
include w

theorem bounded (a : Choice o) :
    Heavy.update A start hub (used stem v a) x ∈ advance U x b y :=
  Submodule.mem_sup.mpr ⟨_,w.fixed a,_,Submodule.mem_span_singleton.mpr
    ⟨_,rfl⟩,sub_add_cancel _ _⟩

theorem strict (best : Top A start hub o stem v better a) (t) (h : better t a) :
    Heavy.update A start hub (used stem v t) x ∈ U := by
  have k := w.fixed t
  rwa [best.2 t h,zero_smul,sub_zero] at k

theorem realized (best : Top A start hub o stem v better a) :
    advance U x b y = U ⊔ Submodule.span F {Heavy.update A start hub (used stem v a) x} := by
  apply le_antisymm
  · apply sup_le le_sup_left
    rw [Submodule.span_singleton_le_iff_mem]
    let V := U ⊔ Submodule.span F {Heavy.update A start hub (used stem v a) x}
    have u : Heavy.update A start hub (used stem v a) x ∈ V :=
      Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
    have k := V.sub_mem u (Submodule.mem_sup_left (w.fixed a))
    rw [sub_sub_cancel] at k
    simpa only [inv_smul_smul₀ best.1] using
      V.smul_mem (Heavy.slope A start hub (used stem v a))⁻¹ k
  refine sup_le le_sup_left ?_
  rw [Submodule.span_singleton_le_iff_mem]
  exact w.bounded a

theorem read (best : Top A start hub o stem v better a) {e : Dual F (N → F)}
    (k : e ∈ tests U) (t : e y ≠ 0) :
    b = (e (Heavy.update A start hub (used stem v a) x) /
      Heavy.slope A start hub (used stem v a) - e x) / e y := by
  have u := k _ (w.fixed a)
  rw [map_sub,sub_eq_zero,map_smul,smul_eq_mul,map_add,map_smul,smul_eq_mul] at u
  rw [u,mul_div_cancel_left₀ _ best.1,add_sub_cancel_left,mul_div_cancel_right₀ _ t]

end Uniform
end NR15.Flag.Pf.Tag.Setting
