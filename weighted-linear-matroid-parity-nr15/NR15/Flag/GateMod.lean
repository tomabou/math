import NR15.Flag.GateBasis

/-! If a prefix contains every response of some heavy arms, the
unmodified columns of those arms span at most a line modulo that
prefix. This follows directly from four vanishing circuit entries. -/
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


private theorem pivot {K I E : Type} [CommRing K] [IsDomain K]
    {c : Circuit K E I} {e f : E} {i j : I}
    (a : c.result e i = 0) (b : c.result f j = 0)
    (g : c.result e j = 0) (d : c.result f i = 0) :
    c.value e i * c.value f j = c.value e j * c.value f i := by
  have z : c.Q e i * c.Q f j = c.Q e j * c.Q f i := by
    apply mul_left_cancel₀ (mul_ne_zero c.nonzero c.nonzero)
    rw [mul_mul_mul_comm,mul_mul_mul_comm c.F c.F (c.Q e j),sub_eq_zero.mp a,sub_eq_zero.mp b,
      sub_eq_zero.mp g,sub_eq_zero.mp d]
    ring
  exact (Polynomial.constantCoeff.map_mul _ _).symm.trans
    ((congrArg Polynomial.constantCoeff z).trans (Polynomial.constantCoeff.map_mul _ _))

variable [Fintype H] {B : Set J}

def covers (A : Wedge.Form F (N → F)) (start : Dual F (N → F))
    (hub : N) (o : C → H) (stem : H → N) (v : C → N → F)
    (arm : J → N → F) (B : Set J) (U : Submodule F (N → F)) : Prop :=
  ∀ i ∈ B, ∀ a : Choice o, Heavy.update A start hub (used stem v a) (arm i) ∈ U

local notation "r" => direct o stem v start hub arm

variable (g : (direct o stem v start hub arm).NeutralFree A)
  (h : covers A start hub o stem v arm B U)
include g h

theorem cross_columns (a : i ∈ B) (b : j ∈ B)
    (e f : Dual F (N → F)) (m : e ∈ tests U) (n : f ∈ tests U) :
    e (arm i) * f (arm j) = e (arm j) * f (arm i) := by
  have t (k) (p : k ∈ B) (w) (l : w ∈ tests U) :
      (build g).circuit.result w k = 0 :=
    g.vanish fun z => l _ (h k p z)
  have w := pivot (t i a _ m) (t j b _ n) (t j b _ m) (t i a _ n)
  rw [g.value,g.value,g.value,g.value,← map_mul,← map_mul] at w
  exact MvPolynomial.C_injective _ _ w

theorem on_line (a : i ∈ B) (live : arm i ∉ U) (b : j ∈ B) :
    ∃ z : F, arm j - z • arm i ∈ U := by
  obtain ⟨e,m,n⟩ := separate live
  refine ⟨e (arm j) / e (arm i),?_⟩
  by_contra s
  obtain ⟨f,y,t⟩ := separate s
  apply t
  rw [map_sub,map_smul,smul_eq_mul,sub_eq_zero,div_mul_eq_mul_div,eq_div_iff n,
    mul_comm,cross_columns g h a b e f m y]

theorem projected (a : i ∈ B) (live : arm i ∉ U) :
    Submodule.span F (arm '' B) ≤ U ⊔ Submodule.span F {arm i} := by
  apply Submodule.span_le.mpr
  rintro _ ⟨j,b,rfl⟩
  obtain ⟨z,w⟩ := on_line g h a live b
  exact Submodule.mem_sup.mpr ⟨_,w,_,Submodule.mem_span_singleton.mpr ⟨z,rfl⟩,sub_add_cancel _ _⟩

end NR15.Flag.Pf.Tag.Setting
