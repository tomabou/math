import NR15.Flag.GateBest

/-! Read every subset of arms together with all its side responses.
A one-dimensional insertion is automatically fresh, including in the
presence of any earlier correction representative. -/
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

variable {B D : Set J} {p : H}

def outputs (A : Wedge.Form F (N → F)) (start : Dual F (N → F))
    (hub : N) (o : C → H) (stem : H → N) (v : C → N → F)
    (arm : J → N → F) (B : Set J) :=
  Submodule.span F {x | ∃ i ∈ B, ∃ a : Choice o,
    Heavy.update A start hub (used stem v a) (arm i) = x}

theorem reached (A : Wedge.Form F (N → F)) (start : Dual F (N → F))
    (hub : N) (o : C → H) (stem : H → N) (v : C → N → F)
    (arm : J → N → F) (B : Set J) :
    covers A start hub o stem v arm B (outputs A start hub o stem v arm B) :=
  fun i h a => Submodule.subset_span ⟨i,h,a,rfl⟩

theorem covers.le (h : covers A start hub o stem v arm B U) :
    outputs A start hub o stem v arm B ≤ U := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,h',a,rfl⟩
  exact h i h' a

local notation "P" => outputs A start hub o stem v arm

theorem below (h : B ⊆ D) : P B ≤ P D :=
  covers.le (fun i t => reached _ _ _ _ _ _ _ D i (h t))

theorem output_fresh (m : Heavy.Arms o p stem v arm) (a : j ∉ B) :
    arm j ∉ outputs A start (stem p) o stem v arm B ⊔ Submodule.span F (arm '' B) := by
  obtain ⟨f,h,s,r,q,n⟩ := m j
  have left : outputs A start (stem p) o stem v arm B ≤ LinearMap.ker f := by
    apply covers.le
    intro i k t
    rw [LinearMap.mem_ker]
    unfold used
    rw [Heavy.project _ _ _ _ _ _ h (Heavy.kills s r t),
      n i (by rintro rfl;exact a k),mul_zero]
  have right : Submodule.span F (arm '' B) ≤ LinearMap.ker f :=
    missing fun i k => n i (by rintro rfl;exact a k)
  intro z
  exact one_ne_zero (q.symm.trans (sup_le left right z))

theorem choice_in (c : x ∈ Submodule.span F (arm '' B))
    (d : y ∈ Submodule.span F (arm '' B))
    (m : Heavy.Arms o p stem v arm) (a : j ∉ B) :
    arm j ∉ outputs A start (stem p) o stem v arm B ⊔ Submodule.span F {x,y} := by
  apply mt _ (output_fresh (A:=A) (start:=start) m a)
  have t : Submodule.span F {x,y} ≤ Submodule.span F (arm '' B) := by
    apply Submodule.span_le.mpr
    rintro z r
    rcases Set.mem_insert_iff.mp r with rfl|r
    · exact c
    rw [Set.mem_singleton_iff.mp r]
    exact d
  exact fun h => (sup_le_sup_left t (outputs A start (stem p) o stem v arm B)) h

theorem Uniform.inserted {better : Choice o → Choice o → Prop} {a : Choice o}
    (w : Uniform o stem v start hub A (P B) (arm j) x b)
    (best : Top A start hub o stem v better a) :
    P (insert j B) = advance (P B) (arm j) b x := by
  apply le_antisymm
  · apply covers.le
    intro t v a
    rcases Set.mem_insert_iff.mp v with rfl|p
    · exact w.bounded _
    exact Submodule.mem_sup_left (reached _ _ _ _ _ _ _ B t p a)
  rw [w.realized best]
  apply sup_le (below (Set.subset_insert _ _))
  rw [Submodule.span_singleton_le_iff_mem]
  exact reached _ _ _ _ _ _ _ _ j (Set.mem_insert _ _) a

end NR15.Flag.Pf.Tag.Setting
