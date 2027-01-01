import FastLDMI.Audit.DigitSteps.Correct
import FastLDMI.ScalingFinal

/-! # Simulation by widening only the two digit subroutines -/

namespace FastLDMI.Gate.Route
open Scaling Scaling.Driver Scaling.DigitSteps
set_option synthInstance.maxSize 2700
set_option maxRecDepth 3800
set_option maxHeartbeats 270000
set_option linter.unusedSectionVars false

variable {X S A B C : Type} {m : ℕ} {P Q : Routines X S m}

structure Extends (P Q : Routines X S m) : Prop where
  first : ∀ {x y k}, P.first x y k → Q.first x y k
  next : ∀ {x y k}, P.next x y k → Q.next x y k

namespace Extends
variable (h : Extends P Q)

def block : Block P → Block Q
  | .unit o => .unit o
  | .first x y k e => .first x y k (h.first e)
  | .next x y k e => .next x y k (h.next e)

theorem map_embed (l : List Op) : (embed P l).map h.block = embed Q l := by
  rw [embed,List.map_map]
  rfl

theorem map_guard {f : A → Bool} (p : Code f) (x : A) :
    (guardLog P p x).map h.block = guardLog Q p x := by
  simp only [guardLog,List.map_append,h.map_embed]
  rfl

def Simulates {a b : Task A B} (u : Script P a) (v : Script Q b) :=
  ∀ ⦃x y l⦄, execute u x y l → execute v x y (l.map h.block)

variable {h : Extends P Q}
  {a a' : Task A B} {b b' : Task B C}
  {s : Script P a} {s' : Script Q a'}
  {u : Script P b} {u' : Script Q b'}

theorem Simulates.seq (g : h.Simulates s s') (k : h.Simulates u u') :
    h.Simulates (.seq s u) (.seq s' u') := by
  intro x y l e
  rw [execute] at e ⊢
  obtain ⟨v,p,q,c,d,rfl⟩ := e
  exact ⟨v,_,_,g c,k d,by rw [List.map_append,List.map_append]; rfl⟩

theorem Simulates.save (g : h.Simulates s s') :
    h.Simulates (.save s) (.save s') := by
  intro x y l e
  rw [execute] at e ⊢
  obtain ⟨v,p,c,rfl,rfl⟩ := e
  exact ⟨v,_,g c,rfl,by rw [List.map_append]; rfl⟩

theorem Simulates.loop {f : A → Bool} (c : Code f) {u u' : Task A A}
    {v : Script P u} {v' : Script Q u'} (g : h.Simulates v v') :
    h.Simulates (.loop c v) (.loop c v') := by
  intro x y l e
  rw [execute] at e ⊢
  induction e with
  | stop x r =>
    rw [h.map_guard]
    exact .stop x r
  | step r p _ ih =>
    rw [List.map_append,List.map_append,h.map_guard]
    exact .step r (g p) ih

variable (h : Extends P Q)
theorem localOp {f : A → B} (p : Code f) : h.Simulates (.localOp p) (.localOp p) := by
  intro x y l e
  rw [execute] at e ⊢
  obtain ⟨rfl,rfl⟩ := e
  exact ⟨rfl,h.map_embed _⟩

theorem opening : h.Simulates .first .first := by
  intro x y l e
  rw [execute] at e ⊢
  obtain ⟨k,t,rfl⟩ := e
  exact ⟨k,h.first t,rfl⟩

theorem refine : h.Simulates .next .next := by
  intro x y l e
  rw [execute] at e ⊢
  obtain ⟨k,t,rfl⟩ := e
  exact ⟨k,h.next t,rfl⟩

theorem prep : h.Simulates (prepScript P) (prepScript Q) :=
  ((h.localOp _).seq (Simulates.loop _ (h.localOp _))).save.seq (h.localOp _)

theorem place : h.Simulates (placeScript P) (placeScript Q) :=
  ((h.localOp _).seq (Simulates.loop _ (h.localOp _))).save.seq (h.localOp _)

theorem boot : h.Simulates (bootScript P) (bootScript Q) :=
  ((h.localOp _).seq h.opening).save

theorem advance : h.Simulates (advanceScript P) (advanceScript Q) :=
  ((h.localOp _).seq ((h.localOp _).seq h.refine).save).seq (h.localOp _)

theorem run : h.Simulates (program P) (program Q) :=
  (((h.prep.seq h.place).seq h.boot).seq (Simulates.loop _ h.advance)).seq (h.localOp _)

theorem main {p q : Routines X (Answer m S) m} (g : Extends p q) :
    g.Simulates (optimizer p) (optimizer q) :=
  g.run.seq (g.localOp _)

end Extends

end FastLDMI.Gate.Route
