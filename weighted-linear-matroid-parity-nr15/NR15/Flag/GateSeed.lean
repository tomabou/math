import NR15.Flag.GatePrior
import NR15.Flag.GateSpan

/-! Dependent contact signatures require either no correction, or
one multiple of the earliest surviving heavy column. -/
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

variable [Fintype H] {p : H} {order : J → ℕ}
  {D : Type} [AddCommGroup D] [Module F D]
  {c : (N → F) →ₗ[F] D}

def gate (A : Wedge.Form F (N → F)) (start : Dual F (N → F))
    (hub : N) (o : C → H) (stem : H → N) (v : C → N → F)
    (arm : J → N → F) (order : J → ℕ) (i : J) :
    Position o stem v start hub arm A where
  old := prior order i
  initial := outputs A start hub o stem v arm (prior order i)
  earlier := reached _ _ _ _ _ _ _ _

structure Seed (A : Wedge.Form F (N → F)) (start : Dual F (N → F))
    (hub : N) (o : C → H) (stem : H → N) (v : C → N → F)
    (arm : J → N → F) (order : J → ℕ) (i j : J) (b : F) : Prop where
  old : Earliest (gate A start hub o stem v arm order i).initial arm order (prior order i) j
  nonzero : b ≠ 0
  correction : Uniform o stem v start hub A
    (gate A start hub o stem v arm order i).initial (arm i) (arm j) b

local notation "G" => gate A start (stem p) o stem v arm order

theorem dependent
    (g : (direct o stem v start (stem p) arm).NeutralFree A)
    (m : Heavy.Matches A start o p stem v c)
    (w : c (arm i) ∈ Submodule.span F ((c ∘ arm) '' prior order i)) :
    Uniform o stem v start (stem p) A (G i).initial (arm i) 0 0 ∨
      ∃ j b, Seed A start (stem p) o stem v arm order i j b := by

  let U := (G i).initial
  have h := (G i).earlier
  by_cases a : ∀ j ∈ prior order i, arm j ∈ U
  · let l : Line U arm (prior order i) :=
      ⟨0,Or.inl rfl,fun z => (z rfl).elim,(missing a).trans le_sup_left⟩
    obtain ⟨b,r⟩ := l.adjust h m w
    left
    change Uniform _ _ _ _ _ _ _ _ 0 b at r
    exact ⟨fun t => by simpa using r.fixed t⟩
  push Not at a
  obtain ⟨j,e⟩ := earliest (order:=order) a
  obtain ⟨b,r⟩ := (e.line g h).adjust h m w
  change Uniform _ _ _ _ _ _ _ _ (arm j) b at r
  by_cases z : b = 0
  · left
    subst b
    exact ⟨fun t => by simpa using r.fixed t⟩
  exact Or.inr ⟨j,b,e,z,r⟩

end NR15.Flag.Pf.Tag.Setting
