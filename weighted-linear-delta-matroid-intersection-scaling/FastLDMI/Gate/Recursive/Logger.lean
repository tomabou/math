import FastLDMI.Gate.Recursive.Map

/-! # Exact transport for logger calls, with no assumptions about other inputs -/

namespace FastLDMI.Gate.Recursive
open Numeric Numeric.Entry Global CallTree
open CallTree.Recursive (Trace Tape Event steps walk Datum block spine body frames
  chainLog chain_time solve_iff body_time wrap)
noncomputable section
set_option synthInstance.maxSize 2700
set_option maxRecDepth 3800
set_option maxHeartbeats 270000
set_option linter.unusedSectionVars false


variable {K : Type} [Field K] [DecidableEq K] {i : ℕ}
  {p q : Bank (rows i) i K} {j : Datum i K}
  {s : Raw.Bundle i K} {y : TS2.Recursive.Log i K} {t : ℕ}

def Witness (p : Bank (rows i) i K) (j : Datum i K)
    (y : TS2.Recursive.Log i K) (t : ℕ) (s : Raw.Bundle i K) (l : Tape p) :=
  walk p j s l ∧ (Raw.deliver s).val = y ∧ sumCost (chainLog p j s l) = t

theorem logger : Raw.logger p j y t ↔ ∃ s l, Witness p j y t s l := by
  constructor
  · rintro ⟨s,m,u,⟨n,b,rfl⟩,⟨rfl,rfl⟩,rfl⟩
    obtain ⟨l,r,rfl⟩ := (solve_iff p j s n).mp b
    exact ⟨s,l,r,rfl,chain_time _ _ _ _⟩
  · rintro ⟨s,l,u,rfl,r⟩
    have z := (solve_iff p j s _).mpr ⟨l,u,rfl⟩
    exact ⟨s,_,_,⟨_,z,rfl⟩,⟨rfl,rfl⟩,r.symm.trans (chain_time p j s l)⟩

theorem realize {l : Tape p} (a : Witness p j y t s l) :
    ∃ f : Trace p, steps p j f ∧ f.answer = y ∧ f.time = t ∧ f.last = s ∧ f.tape = l := by
  obtain ⟨e,h,q⟩ := Sequence.expand (chainLog p j s l)
  exact ⟨⟨s,l,e⟩,⟨a.1,h⟩,a.2.1,q.trans a.2.2,rfl,rfl⟩

theorem transport {l : Tape q} (a : Witness q j y t s l)
    (u : Gate.Route.Widen (Raw.machine q) (Raw.machine (Gate.Route.edit q p)).op) :
    ∃ l' : Tape (Gate.Route.edit q p), Witness (Gate.Route.edit q p) j y t s l' ∧
      billed l' = billed l :=
  ⟨l.map (shift u),⟨shift_walk u a.1,a.2.1,(shift_cost u l).trans a.2.2⟩,shift_bill u l⟩

theorem transfer {l : Tape q} (same : Gate.Route.edit q p = p)
    (H : ∀ B r a w k, Global.execute q B r a w k → Global.execute p B r a w k)
    (a : Witness q j y t s l) :
    ∃ l' : Tape p, Witness p j y t s l' ∧ billed l' = billed l := by
  have H' : ∀ B r a w k, Global.execute q B r a w k →
      Global.execute (Gate.Route.edit q p) B r a w k := by rw [same]; exact H
  have out := transport (p:=p) a ⟨fun {x a w t} => H' x.tree x.raw a w t⟩
  rw [same] at out
  exact out

/-- The full state, including the list of gauge matrices, survives.
Every charged command has the same operands, result and cost. -/
theorem paired (same : Gate.Route.edit q p = p)
    (H : ∀ B r a w k, Global.execute q B r a w k → Global.execute p B r a w k)
    (src : Raw.logger q j y t) :
    Raw.logger p j y t ∧ ∃ (g : Trace q) (f : Trace p), steps q j g ∧ steps p j f ∧
      g.answer = y ∧ g.time = t ∧ f.answer = y ∧ f.time = t ∧
      f.last = g.last ∧ billed f.tape = billed g.tape := by
  obtain ⟨s,l,d⟩ := logger.mp src
  obtain ⟨l',e,m⟩ := transfer same H d
  obtain ⟨g,w,a,c,x,b⟩ := realize d
  obtain ⟨f,r,z,k,x',b'⟩ := realize e
  exact ⟨logger.mpr ⟨s,l',e⟩,g,f,w,r,a,c,z,k,x'.trans x.symm,by rw [b',b,m]⟩

theorem edit_eq (same : q = {p with high := {p.high with batch := q.high.batch}}) :
    Gate.Route.edit q p = p := by
  rw [same]
  rfl

theorem synchronized (same : q = {p with high := {p.high with batch := q.high.batch}})
    (H : ∀ B r a w k, Global.execute q B r a w k → Global.execute p B r a w k)
    (src : Raw.logger q j y t) :
    Raw.logger p j y t ∧ ∃ (g : Trace q) (f : Trace p), steps q j g ∧ steps p j f ∧
      g.answer = y ∧ g.time = t ∧ f.answer = y ∧ f.time = t ∧
      f.last = g.last ∧ route f = route g ∧
      ∀ B r a w, Console.Activity.command B r a w ∈ route f →
        ∃ k, Global.execute q B r a w k := by
  obtain ⟨d,g,f,u,v,a,c,x,b,z,m⟩ := paired (edit_eq same) H src
  have eq : route f = route g := congrArg (List.map Prod.fst) m
  exact ⟨d,g,f,u,v,a,c,x,b,z,eq,by rw [eq]; exact present g⟩

end
end FastLDMI.Gate.Recursive
