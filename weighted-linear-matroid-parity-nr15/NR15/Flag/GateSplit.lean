import NR15.Flag.GateGap
import NR15.Tier.Split

/-! Restrict ordinary no-neutrality to the side stars. The required
nonzero stem coefficient follows from any visible heavy coordinate
which cannot be supported on the sides or the heavy stem. -/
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

open Heavy
variable [Fintype H] {p : H} {S : Type} [Fintype S]
  {s : S → C} {y : J → C}

local notation "d" => direct (o ∘ s) stem (v ∘ s) start (stem p) (v ∘ y)

theorem neutral
    (g : Split o p s y)
    (q : cleared A o stem v)
    (e : Dual F (N → F))
    (h : e (axis F (stem p)) = 0)
    (h₁ : ∀ i, e (axis F (stem (o (s i)))) = 0)
    (h₂ : ∀ i, e (v (s i)) = 0)
    (b : ∃ a : Choice o, e (responseOn A start (letter o stem v) a) ≠ 0) :
    (d).NeutralFree A := by
  refine ⟨?_,?_,?_⟩
  · intro a w
    rw [← Split.side_word]
    apply q
    intro z
    apply w
    apply Subtype.ext
    refine eq_empty_of_forall_notMem fun i k => ?_
    have m : s i ∈ (Split.attachSide a).val := mem_image_of_mem s k
    rw [z] at m
    exact notMem_empty _ m
  · intro j a
    change vac (A.C (spoke F (stem p) (v (y j)) *
      product (letter (o ∘ s) stem (v ∘ s)) a)) = 0
    rw [← g.joint_word]
    apply q
    intro z
    have m : y j ∈ (g.join (some j,a)).val := mem_insert_self ..
    rw [z] at m
    exact notMem_empty _ m

  obtain ⟨a,w⟩ := b
  obtain ⟨⟨u,t⟩,rfl⟩ := g.onto a
  have z := kills (o:=o ∘ s) (stem:=stem) (v:=v ∘ s) h₁ h₂ t
  cases u with
  | none =>
    rw [responseOn,Function.comp_apply,Split.join,Split.side_word,project_zero _ _ _ e z] at w
    exact (w rfl).elim
  | some j =>
    rw [responseOn,Function.comp_apply,g.joint_word] at w
    refine ⟨t,?_⟩
    intro b
    apply w
    change e (update A start (stem p) (used stem (v ∘ s) t) (v (y j))) = 0
    unfold used
    rw [project _ _ _ _ _ e h z]
    change Heavy.slope A start (stem p) (product (letter (o ∘ s) stem (v ∘ s)) t) = 0 at b
    rw [b,zero_mul]

end NR15.Flag.Pf.Tag.Setting
