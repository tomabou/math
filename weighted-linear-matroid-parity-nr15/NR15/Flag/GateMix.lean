import NR15.Flag.GateGap
import NR15.Flag.GateLimit

/-! Mixed side labels are handled by multilinearity. A witnessing
set for non-membership is chosen only in the proof. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Pf.Tag.Setting
open NR53 NR53.Wedge NR53.Skew Module NR15.Tier.Tree Finset
open NR15.Root.Tags
open scoped Classical
variable {F N C H J : Type} [Field F] [DecidableEq N] [Fintype N] [Fintype C]
  {o : C → H} {stem : H → N} {v : C → N → F}
  {start : Dual F (N → F)} {hub : N} {arm : J → N → F}
  {A : Wedge.Form F (N → F)} {U W : Submodule F (N → F)}
  {i j : J} {x y z : N → F} {b : F}


def terms (o : C → H) (stem : H → N) (v : C → N → F) (k : ℕ) :=
  {x : Channel F N | ∃ a : Choice o, a.val.card ≤ k ∧ x = used stem v a}

variable [Fintype H] {L k : ℕ}

namespace Crossing
variable (c : Crossing o stem v start hub arm A)

def value : Channel F N →ₗ[F] (N → F) :=
  (NR15.Tier.Tree.test A start).comp (LinearMap.mulLeft F (spoke F hub c.vector))

def replace (a : Choice o) : Crossing o stem v start hub arm A :=
  {c with choice := a}

theorem eq_value (a : Choice o) :
    c.value (used stem v a) = (c.replace a).evaluate := rfl

theorem pick {y : Channel F N} (u : y ∈ Submodule.span F (terms o stem v k))
    (e : c.value y ∉ U) :
    ∃ a : Choice o, a.val.card ≤ k ∧ (c.replace a).evaluate ∉ U := by
  by_contra! h
  apply e
  exact (show Submodule.span F (terms o stem v k) ≤ U.comap c.value from
    Submodule.span_le.mpr (by
      rintro _ ⟨a,z,rfl⟩
      exact h a z)) u

variable {c}
def Gap.replaced (w : c.Gap L) (a : Choice o) : (c.replace a).Gap L :=
  ⟨w.run,w.j,w.index,w.before,w.after,w.left,w.right⟩

theorem mixed {hit earlier after : Prop} {y : Channel F N}
    (q : (direct o stem v start hub arm).NeutralFree A)
    (u : y ∈ Submodule.span F (terms o stem v k))
    (p : earlier → ∀ j ∈ c.index, j ∉ c.old → c.coeff j = 0)
    (f : c.value y ∈ c.initial → after)
    (w : hit → c.value y ≠ 0) (d : hit → Nonempty (c.Gap L)) :
    Limited L k hit earlier after := by
  suffices h : ∃ a : Choice o, a.val.card ≤ k ∧
      ((c.replace a).evaluate ∈ c.initial → after) ∧
      (hit → (c.replace a).evaluate ≠ 0) by
    obtain ⟨a,r,f,w⟩ := h
    exact ⟨_,r,trail (c:=c.replace a) q p f w fun t =>
      (d t).map (fun e => e.replaced a)⟩
  by_cases a : after
  · by_cases b : hit
    · have n : c.value y ∉ (⊥ : Submodule F (N → F)) := by simpa using w b
      obtain ⟨r,v,g⟩ := c.pick u n
      exact ⟨r,v,fun _ => a,fun _ => by simpa using g⟩
    exact ⟨choices o,Nat.zero_le _,fun _ => a,fun e => (b e).elim⟩
  obtain ⟨r,v,g⟩ := c.pick u (mt f a)
  exact ⟨r,v,fun t => (g t).elim,fun _ e => g (e.symm ▸ c.initial.zero_mem)⟩

end Crossing
end NR15.Flag.Pf.Tag.Setting
