import FastLDMI.Gate.Route.Selected

/-! # Every issued command is supported in the more restrictive program

Neither the original nor the restricted command relation needs to be total
or deterministic for the forward transfer. If the original program is rigid,
the result applies to every one of its routed executions at that input.
-/

open LDMI LDMI.Check
namespace FastLDMI.Gate.Route
open CallTree Global Numeric Numeric.Entry Envelope Reduction.Physical
noncomputable section
set_option synthInstance.maxSize 2700
set_option maxRecDepth 3800
set_option maxHeartbeats 270000
set_option linter.unusedSectionVars false

variable {K : Type} [Field K] {z : K → Bool} {n x y t : ℕ}
    {P Q : Program} {test : ZeroOracle z} {J : IntegerInput n x y K}
    {s s' : LDMI.Result n x y}

theorem parallel (d : Q.degree = P.degree) (a : Q.matrices = P.matrices)
    {g : Q.Calls test n x y} (e : Q.routed test J s g) :
    letI := test.equality
    (∀ B r u w k, Global.execute (Q.selected K n x y) B r u w k →
      Global.execute (P.selected K n x y) B r u w k) →
    ∃ f : P.Calls test n x y, P.routed test J s f ∧
      total f = total g ∧ Console.route P f = Console.route Q g := by
  letI := test.equality
  intro H
  exact selected (J:=J) (s:=s) d a H g e

theorem synchronized (d : Q.degree = P.degree) (a : Q.matrices = P.matrices)
    (sk : IsSkew J) (source : Q.Physical test J s t) :
    letI := test.equality
    (∀ B r u w k, Global.execute (Q.selected K n x y) B r u w k →
      Global.execute (P.selected K n x y) B r u w k) →
    ∃ (g : Q.Calls test n x y) (f : P.Calls test n x y),
      Q.routed test J s g ∧ P.routed test J s f ∧
      total f = total g ∧ Console.route P f = Console.route Q g ∧
      t = (prepareDims P.degree n x y).ticks + 1 + total f ∧
      ∀ B r u w, Console.Activity.command B r u w ∈ Console.route P f →
        ∃ k, Global.execute (Q.selected K n x y) B r u w k := by
  letI := test.equality
  intro H
  obtain ⟨g,e,c⟩ := (Q.physical_iff_routed test sk s t).mp source
  obtain ⟨f,w,b,k⟩ := parallel d a e H
  refine ⟨g,f,e,w,b,k,?_,?_⟩
  · rw [d] at c
    rw [b,c]
  · rw [k]
    exact present Q g

theorem lift (d : Q.degree = P.degree) (a : Q.matrices = P.matrices)
    (sk : IsSkew J) (source : Q.Physical test J s t) :
    letI := test.equality
    (∀ B r u w k, Global.execute (Q.selected K n x y) B r u w k →
      Global.execute (P.selected K n x y) B r u w k) →
    ∃ f : P.Calls test n x y, P.routed test J s f ∧
      ∀ B r u w, Console.Activity.command B r u w ∈ Console.route P f →
        ∃ k, Global.execute (Q.selected K n x y) B r u w k := by
  letI := test.equality
  intro H
  obtain ⟨_,f,_,w,_,_,_,u⟩ := synchronized d a sk source H
  exact ⟨f,w,u⟩

theorem forced (d : Q.degree = P.degree) (a : Q.matrices = P.matrices)
    (sk : IsSkew J) (source : Q.Physical test J s t) (rigid : P.Rigid)
    {f : P.Calls test n x y} (target : P.routed test J s' f) :
    letI := test.equality
    (∀ B r u w k, Global.execute (Q.selected K n x y) B r u w k →
      Global.execute (P.selected K n x y) B r u w k) →
    s' = s ∧ t = (prepareDims P.degree n x y).ticks + 1 + total f ∧
      ∀ B r u w, Console.Activity.command B r u w ∈ Console.route P f →
        ∃ k, Global.execute (Q.selected K n x y) B r u w k := by
  letI := test.equality
  intro H
  obtain ⟨_,f',_,w,_,_,c,u⟩ := synchronized d a sk source H
  obtain ⟨p,rfl⟩ := Global.Program.routed_single rigid target w
  exact ⟨p,c,u⟩

end

end FastLDMI.Gate.Route
