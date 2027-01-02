import NR15.Flag.GateFresh

/-! A canonical choice of representative is the earliest visible
heavy arm. Its identity is preserved until its column enters the
output prefix. This also holds when zero corrections are skipped. -/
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

variable [Fintype H] {p : H} {B D : Set J}
  {order : J → ℕ}

structure Earliest (U : Submodule F (N → F)) (arm : J → N → F)
    (order : J → ℕ) (B : Set J) (i : J) : Prop where
  old : i ∈ B
  live : arm i ∉ U
  first : ∀ j ∈ B, arm j ∉ U → order i ≤ order j

theorem earliest (a : ∃ i ∈ B, arm i ∉ U) :
    ∃ i, Earliest U arm order B i := by
  have n : ∃ r, ∃ i ∈ B, arm i ∉ U ∧ order i = r := by
    obtain ⟨_,x,l⟩ := a
    exact ⟨_,_,x,l,rfl⟩
  obtain ⟨i,e,k,w⟩ := Nat.find_spec n
  exact ⟨i,e,k,fun j h g => w.trans_le (Nat.find_min' n ⟨j,h,g,rfl⟩)⟩

namespace Earliest
variable (e : Earliest U arm order B i)

def line (e : Earliest U arm order B i)
    (g : (direct o stem v start hub arm).NeutralFree A)
    (h : covers A start hub o stem v arm B U) : Line U arm B :=
  ⟨arm i,Or.inr ⟨i,e.old,rfl⟩,fun _ => e.live,projected g h e.old e.live⟩

include e
theorem changed (f : Earliest W arm order D j)
    (u : U ≤ W) (s : B ⊆ D) (v : ∀ a ∈ B, ∀ b ∈ D, order b ≤ order a → b ∈ B)
    (q : Function.Injective order) (a : i ≠ j) :
    arm i ∈ W := by
  by_contra n
  have y := f.first _ (s e.old) n
  have t := e.first _ (v _ e.old _ f.old y) (fun b => f.live (u b))
  exact a (q (t.antisymm y))

end Earliest

def prior (order : J → ℕ) (j : J) := {i | order i < order j}

theorem prior_mono (u : order i ≤ order j) : prior order i ⊆ prior order j :=
  fun _ k => lt_of_lt_of_le k u

theorem extend_prior (u : order i < order j) : insert i (prior order i) ⊆ prior order j :=
  Set.insert_subset u (prior_mono u.le)

theorem prior_visible {a b : J}
    (e : Earliest U arm order (prior order i) a)
    (f : Earliest W arm order (prior order j) b)
    (u : U ≤ W) (t : order i < order j)
    (q : Function.Injective order) (r : a ≠ b) :
    arm a ∈ W :=
  e.changed f u (prior_mono t.le)
    (fun _ h _ _ z => lt_of_le_of_lt z h) q r

end NR15.Flag.Pf.Tag.Setting
