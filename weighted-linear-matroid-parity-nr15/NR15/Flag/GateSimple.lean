import NR15.Flag.GateLead

/-! A nonexceptional arm gives one column in its own color. On any
successful side word its true response is exactly this column times
the stem slope, modulo the earlier heavy positions. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Pf.Tag.Setting
open NR53 NR53.Wedge NR53.Skew Module NR15.Tier.Tree Finset
open scoped Classical
variable {F N C H J : Type} [Field F] [DecidableEq N] [Fintype N] [Fintype C] [Fintype H]
  {o : C → H} {stem : H → N} {v : C → N → F}
  {start : Dual F (N → F)} {hub : N} {arm : J → N → F}
  {A : Wedge.Form F (N → F)} {U W : Submodule F (N → F)}
  {i j k : J} {x y z : N → F} {b : F} {p : H} {order : J → ℕ}

local notation "G" => gate A start hub o stem v arm order
local notation "P" => upper A start hub o stem v arm order
local notation "B" => Birth A start hub o stem v arm order
local notation "T" => fun (a : Choice o) i => Heavy.update A start hub (used stem v a) (arm i)
local notation "R" => fun (a : Choice o) => Heavy.slope A start hub (used stem v a)

variable {V : Submodule F (N → F)} {l : Legs A start hub o stem v arm}
  {project : (N → F) →ₗ[F] (N → F)} {a : Choice o}

structure Simple (l : Legs A start hub o stem v arm)
    (order : J → ℕ) (V : Submodule F (N → F)) (i : J) (x : N → F) : Prop where
  shape : x = arm i ∨ ∃ j b, Anchor A start hub o stem v arm order i j b ∧ x = arm i + b • arm j
  placed : x ∈ V
  axis : l.read i x = 1
  part : x ∈ upper A start hub o stem v arm order i
  realization : ∀ a : Choice o, Heavy.slope A start hub (used stem v a) ≠ 0 →
    Heavy.update A start hub (used stem v a) (arm i) -
      Heavy.slope A start hub (used stem v a) • x ∈
        (gate A start hub o stem v arm order i).initial

namespace Color
variable (c : Color l V project)
include c

theorem simple (g : (direct o stem v start hub arm).NeutralFree A)
    (e : arm i ∈ V) (u : ¬ B i) (w : ¬ special l order V i) :
    ∃ x, Simple l order V i x := by
  have make (x : N → F) (place : x ∈ V) (read : l.read i x = 1) (live : x ∈ P i) :
      ∀ a : Choice o, R a ≠ 0 → T a i - R a • x ∈ (G i).initial := by

    intro a d
    by_contra n
    have m : T a i ∈ P i := reached _ _ _ _ _ _ _ _ i (Set.mem_insert _ _) a
    apply w
    refine ⟨_,⟨(P i).sub_mem m ((P i).smul_mem _ live),?_⟩,
      V.sub_mem (c.survives e d) (V.smul_mem _ place),n⟩
    change l.read i (T a i - R a • x) = 0
    rw [map_sub,l.projection,l.self,map_smul,read,smul_eq_mul,sub_self]
  by_cases f : arm i ∈ P i
  · exact ⟨_,Or.inl rfl,e,l.self i,f,make _ e (l.self i) f⟩
  obtain ⟨j,b,r⟩ := representative g u f
  have m := V.add_mem e (V.smul_mem b (c.same r e))
  exact ⟨_,Or.inr ⟨_,_,r,rfl⟩,m,r.normalized l,r.member,make _ m (r.normalized l) r.member⟩

end Color

namespace Simple
variable (s : Simple l order V i x)
include s

theorem fresh : x ∉ (G i).initial :=
  fun h => one_ne_zero (s.axis.symm.trans (l.forward h).2)

theorem located (b : R a ≠ 0) :
    T a i ∈ (G i).initial ⊔ Submodule.span F {x} :=
  Submodule.mem_sup.mpr ⟨_,s.realization a b,_,Submodule.mem_span_singleton.mpr
    ⟨R a,rfl⟩,sub_add_cancel _ _⟩

theorem before (b : R a ≠ 0) :
    x ∈ (G i).initial ⊔ Submodule.span F {T a i} := by
  let U := (G i).initial ⊔ Submodule.span F {T a i}
  have k : T a i ∈ U := Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
  have r := U.sub_mem k (Submodule.mem_sup_left (s.realization a b))
  rw [sub_sub_cancel] at r
  simpa only [inv_smul_smul₀ b] using U.smul_mem (R a)⁻¹ r

end Simple
end NR15.Flag.Pf.Tag.Setting
