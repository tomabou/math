import NR15.Flag.GateMix

/-! A position in a flag consists of the input prefix and the output
prefix. The two need not have equal dimension, since extra columns may
be emitted at that position. -/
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

open NR15.Root.Tags
variable [Fintype H] {L k : ℕ}

structure Position (o : C → H) (stem : H → N) (v : C → N → F)
    (start : Dual F (N → F)) (hub : N) (arm : J → N → F)
    (A : Wedge.Form F (N → F)) where
  old : Set J
  initial : Submodule F (N → F)
  earlier : ∀ j ∈ old, ∀ a : Choice o,
    Heavy.update A start hub (used stem v a) (arm j) ∈ initial

namespace Position
variable (p : Position o stem v start hub arm A)

def input := Submodule.span F (arm '' p.old)

structure Enclosed (L : ℕ) where
  run : Run o stem v start hub arm A
  j : ℕ
  index : j < run.n
  before : run.post (j-1) ≤ p.initial
  after : p.initial ≤ run.post j
  left : L + 2 ≤ j+1
  right : L + 1 + j ≤ run.n

theorem representation (g : x ∈ Submodule.span F (Set.range arm)) :
    ∃ (t : Finset J) (c : J → F), x = ∑ j ∈ t, c j • arm j ∧
      (x ∈ p.input → (↑t : Set J) ⊆ p.old) := by
  let s := if x ∈ p.input then p.old else Set.univ
  have a : x ∈ Submodule.span F (arm '' s) := by
    unfold s
    split
    · assumption
    rw [Set.image_univ]
    exact g

  obtain ⟨t,h,c,e⟩ := (Submodule.mem_span_image_iff_exists_fun F).mp a
  let f : J → F := fun j => if u : j ∈ t then c ⟨j,u⟩ else 0
  refine ⟨t,f,?_,fun u => by simpa only [s,ite_eq_left u] using h⟩
  rw [← t.sum_attach (fun i => f i • arm i)]
  rw [← e]
  apply sum_congr rfl
  intro i _
  simp [f]

theorem next {hit after : Prop} {y : Channel F N}
    (q : (direct o stem v start hub arm).NeutralFree A)
    (g : x ∈ Submodule.span F (Set.range arm))
    (u : y ∈ Submodule.span F (terms o stem v k))
    (f : Heavy.update A start hub y x ∈ p.initial → after)
    (w : hit → Heavy.update A start hub y x ≠ 0)
    (d : hit → Nonempty (p.Enclosed L)) :
    Limited L k hit (x ∈ p.input) after := by
  obtain ⟨t,c,e,h⟩ := p.representation g
  let z : Crossing o stem v start hub arm A :=
    ⟨choices o,x,t,c,e,p.old,p.initial,fun i _ => p.earlier i⟩
  refine Crossing.mixed (c:=z) q u ?_ f w ?_
  · intro a i b g
    exact (g (h a b)).elim
  intro a
  obtain ⟨v⟩ := d a
  exact ⟨⟨v.run,v.j,v.index,v.before,v.after,v.left,v.right⟩⟩

end Position
end NR15.Flag.Pf.Tag.Setting
