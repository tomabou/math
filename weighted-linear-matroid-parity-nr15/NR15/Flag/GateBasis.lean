import NR15.Flag.GateTrail
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! No symbols are required in the input. We may use probes
themselves as names and take every linear test at the same time. -/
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


def direct [Fintype H] (o : C → H) (stem : H → N) (v : C → N → F)
    (start : Dual F (N → F)) (hub : N) (arm : J → N → F) :
    Setting o stem v (id : Probe F (N → F) → _) (Dual F (N → F)) J where
  side := ⟨(fun i => (axis F (stem i),0)),fun i => (v i,0),fun _ => rfl,fun _ => rfl⟩
  order := (univ : Finset H).toList
  nodup := nodup_toList _
  all := fun _ => mem_toList.mpr (mem_univ _)
  x := (0,start)
  y := (axis F hub,0)
  test := fun e => (0,e)
  arm := fun j => (arm j,0)
  start := start
  hub := hub
  row := id
  column := arm
  tx := rfl
  hy := rfl
  tz := fun _ => rfl
  aw := fun _ => rfl

def tests (U : Submodule F (N → F)) : Set (Dual F (N → F)) :=
  { f | ∀ x ∈ U, f x = 0 }

theorem separate (h : x ∉ U) : ∃ p ∈ tests U, p x ≠ 0 := by
  obtain ⟨p,z,k⟩ := Submodule.exists_dual_map_eq_bot_of_notMem h inferInstance
  refine ⟨p,?_,z⟩
  intro y u
  have m : p y ∈ U.map p := Submodule.mem_map_of_mem u
  rwa [k,Submodule.mem_bot] at m

theorem independent (h : ∀ a : F, y - a • x ∉ U) :
    ¬ Circuit.Proportional (tests U) (fun e => e x) (fun e => e y) := by
  rintro ⟨e,_,r,_,w⟩
  obtain ⟨p,z,k⟩ := separate (h (e y / e x))
  apply k
  rw [map_sub,map_smul,smul_eq_mul,sub_eq_zero,div_mul_eq_mul_div,eq_div_iff r]
  rw [mul_comm,w _ z,mul_comm]

end NR15.Flag.Pf.Tag.Setting
