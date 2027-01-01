import FastLDMI.Gate.Recursive.Logger
import FastLDMI.Gate.Recursive.Time

/-! # Every deterministic replay uses the protected command instances -/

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

theorem report_det (det : Numeric.Deterministic (Raw.machine p).op) :
    (Raw.report p).Deterministic := by
  have d := ((Raw.determinate (Logger.room i) p).functional det (Logger.room i)).deterministic
  constructor
  · rintro j ⟨x,l⟩ ⟨y,t⟩ _ _ ⟨_,a,rfl,rfl⟩ ⟨_,b,rfl,rfl⟩
    obtain ⟨e,rfl⟩ := d.1 a b
    exact ⟨Prod.ext e rfl,rfl⟩
  rintro j ⟨x,l⟩ ⟨y,t⟩ _ _ ⟨_,a,rfl,rfl⟩ ⟨_,b,rfl,rfl⟩
  obtain ⟨e,rfl⟩ := d.2 a b
  exact ⟨Prod.ext e rfl,rfl⟩

theorem one (det : Numeric.Deterministic (Raw.machine p).op) :
    Function.Injective (block (p:=p)) := by
  intro a b h
  cases a <;> cases b <;> simp only [block] at h <;> try (cases h <;> rfl)
  · obtain ⟨rfl,_⟩ := Scaling.DigitSteps.Block.first.inj h
    congr 1
    exact Child.unique _ _ (Raw.determinate (Logger.room i) p) det
  · obtain ⟨rfl,_⟩ := Scaling.DigitSteps.Block.next.inj h
    congr 1
    exact Child.unique _ _ (Raw.determinate (Logger.room i) p) det

theorem fixed (det : Numeric.Deterministic (Raw.machine p).op)
    {f g : Trace p} (r : steps p j f) (h : steps p j g) :
    f.last = g.last ∧ f.tape = g.tape ∧ f.time = g.time := by
  obtain ⟨a,b⟩ := Scaling.DigitSteps.single (Scaling.Driver.program (Raw.report p))
    (report_det det) r.1 h.1
  have u : f.tape = g.tape := List.map_injective_iff.mpr (one det) b
  exact ⟨a,u,by rw [exact_time det r,exact_time det h,a,u]⟩

theorem logger_exact (det : Numeric.Deterministic (Raw.machine p).op) :
    Raw.logger p j y t ↔ ∃ f : Trace p, steps p j f ∧ f.answer = y ∧ f.time = t := by
  constructor
  · intro e
    obtain ⟨s,l,d⟩ := logger.mp e
    obtain ⟨f,r,a,b,_,_⟩ := realize d
    exact ⟨f,r,a,b⟩
  · rintro ⟨f,r,rfl,rfl⟩
    exact logger.mpr ⟨f.last,f.tape,r.1,rfl,(exact_time det r).symm⟩

theorem forced_billed (same : Gate.Route.edit q p = p)
    (H : ∀ B r a w k, Global.execute q B r a w k → Global.execute p B r a w k)
    (src : Raw.logger q j y t) (det : Numeric.Deterministic (Raw.machine p).op)
    {f : Trace p} (run : steps p j f) :
    f.answer = y ∧ f.time = t ∧
    (∃ g : Trace q, steps q j g ∧ g.answer = y ∧ g.time = t ∧ f.last = g.last ∧
      billed f.tape = billed g.tape) ∧
    ∀ B r a w k, (Console.Activity.command B r a w,k) ∈ billed f.tape →
      Global.execute q B r a w k := by
  obtain ⟨_,g,h,v,e,a,b,c,d,z,m⟩ := paired same H src
  obtain ⟨x,u,t'⟩ := fixed det run e
  have b' := (congrArg billed u).trans m
  refine ⟨?_,t'.trans d,⟨g,v,a,b,x.trans z,b'⟩,by rw [b']; exact charged g.tape⟩
  rw [Trace.answer,x]
  exact c

theorem forced (same : q = {p with high := {p.high with batch := q.high.batch}})
    (H : ∀ B r a w k, Global.execute q B r a w k → Global.execute p B r a w k)
    (src : Raw.logger q j y t) (det : Numeric.Deterministic (Raw.machine p).op)
    {f : Trace p} (run : steps p j f) :
    f.answer = y ∧ f.time = t ∧
    (∃ g : Trace q, steps q j g ∧ g.answer = y ∧ g.time = t ∧ f.last = g.last ∧
      route f = route g) ∧
    ∀ B r a w, Console.Activity.command B r a w ∈ route f →
      ∃ k, Global.execute q B r a w k := by
  obtain ⟨a,b,⟨g,v,c,d,z,m⟩,_⟩ := forced_billed (edit_eq same) H src det run
  have e : route f = route g := congrArg (List.map Prod.fst) m
  exact ⟨a,b,⟨g,v,c,d,z,e⟩,by rw [e]; exact present g⟩

end
end FastLDMI.Gate.Recursive
