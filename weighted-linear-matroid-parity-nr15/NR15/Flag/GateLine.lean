import NR15.Flag.GateMod
import NR15.Tier.Restricted

/-! Moving to the next correction representative. Retain an old
column whenever possible. In particular a genuine change discards
the whole visible line, not just a nominated column. -/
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

variable [Fintype H] {B : Set J}

structure Line (U : Submodule F (N → F)) (arm : J → N → F) (B : Set J) where
  source : N → F
  real : source = 0 ∨ ∃ i ∈ B, source = arm i
  visible : source ≠ 0 → source ∉ U
  onto : Submodule.span F (arm '' B) ≤ U ⊔ Submodule.span F {source}

theorem missing (h : ∀ i ∈ B, arm i ∈ U) : Submodule.span F (arm '' B) ≤ U := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,b,rfl⟩
  exact h i b

theorem line
    (g : (direct o stem v start hub arm).NeutralFree A)
    (h : covers A start hub o stem v arm B U) :
    Nonempty (Line U arm B) := by
  by_cases a : ∀ i ∈ B, arm i ∈ U
  · exact ⟨⟨0,Or.inl rfl,fun n => (n rfl).elim,(missing a).trans le_sup_left⟩⟩
  push Not at a
  obtain ⟨i,b,c⟩ := a
  exact ⟨⟨arm i,Or.inr ⟨i,b,rfl⟩,fun _ => c,projected g h b c⟩⟩

namespace Line
variable {D : Set J} (l : Line W arm D)

theorem member : l.source ∈ Submodule.span F (arm '' D) := by
  rcases l.real with a|⟨i,h,b⟩
  · rw [a]; exact Submodule.zero_mem _
  exact Submodule.subset_span ⟨i,h,b.symm⟩

theorem renewal
    (g : (direct o stem v start hub arm).NeutralFree A)
    (h : covers A start hub o stem v arm B U)
    (sub : D ⊆ B) :
    ∃ r : Line U arm B, l.source ∈ U ∨ r.source = l.source := by
  by_cases a : l.source ∈ U
  · obtain ⟨r⟩ := line g h
    exact ⟨r,Or.inl a⟩
  refine ⟨⟨l.source,?_,fun _ => a,?_⟩,Or.inr rfl⟩
  · rcases l.real with e|⟨i,m,e⟩
    · exact Or.inl e
    exact Or.inr ⟨i,sub m,e⟩
  rcases l.real with e|⟨i,m,e⟩
  · exact (a (e.symm ▸ U.zero_mem)).elim
  rw [e] at a ⊢
  exact projected g h (sub m) a

theorem change (r : Line U arm B) (a : l.source ∈ U) (v : r.source ≠ 0) (b : F) :
    r.source - b • l.source ∉ U := by
  intro w
  apply r.visible v
  simpa using U.add_mem w (U.smul_mem b a)

end Line
end NR15.Flag.Pf.Tag.Setting
