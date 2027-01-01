import FastLDMI.Gate.Route.Script
import FastLDMI.Audit.Whole.Equivalence

/-! # Replacing the middle subroutine preserves all reduction primitives -/

namespace FastLDMI.Gate.Route
open Scaling Scaling.Driver Scaling.DigitSteps
set_option synthInstance.maxSize 2700
set_option maxRecDepth 3800
set_option maxHeartbeats 270000
set_option linter.unusedSectionVars false

variable {X S A B C : Type} {m : ℕ} {P Q : Routines X S m}

namespace Extends
variable (h : Extends P Q)

def event : Whole.Event P → Whole.Event Q
  | .reduction e => .reduction e
  | .scaling b => .scaling (h.block b)

theorem cost (e : Whole.Event P) : (h.event e).cost = e.cost := by
  cases e with
  | reduction => rfl
  | scaling b => cases b <;> rfl

theorem ticks (l : Whole.Tape P) : Whole.ticks (l.map h.event) = Whole.ticks l := by
  simp only [Whole.ticks,List.map_map,Function.comp_def,h.cost]

theorem shell (l : List LDMI.Event) : (Whole.shell P l).map h.event = Whole.shell Q l := by
  rw [Whole.shell,List.map_map]
  rfl

theorem inner (l : Log P) : (Whole.inner l).map h.event = Whole.inner (l.map h.block) := by
  simp only [Whole.inner,List.map_map]
  rfl

theorem join (a c : List LDMI.Event) (b : Whole.Tape P) :
    (Whole.join a b c).map h.event = Whole.join a (b.map h.event) c := by
  simp only [Whole.join,List.map_append,h.shell]

def Same (u : Whole.Route P A B) (v : Whole.Route Q A B) :=
  ∀ ⦃x y l⦄, u x y l → v x y (l.map h.event)

variable {h : Extends P Q}

theorem Simulates.script {a b : Task A B} {u : Script P a} {v : Script Q b}
    (e : h.Simulates u v) : h.Same (Whole.script u) (Whole.script v) := by
  rintro x y l ⟨i,p,rfl⟩
  exact ⟨_,e p,h.inner _⟩

theorem Same.feed {u : Whole.Route P (Arg A m) B} {v : Whole.Route Q (Arg A m) B}
    (e : h.Same u v) : h.Same (Whole.feed u) (Whole.feed v) :=
  fun _ _ _ d => e d

theorem Same.one {u : Whole.Route P (ℚ × A) B} {v : Whole.Route Q (ℚ × A) B}
    (e : h.Same u v) : h.Same (Whole.withOne u) (Whole.withOne v) := by
  rintro x y l ⟨i,p,rfl⟩
  refine ⟨_,e p,?_⟩
  rw [List.map_append,h.inner,List.map_append,h.map_embed]
  rfl

theorem Same.splice {D U V W : Type} {o : LDMI.Ops V W} {f : A → U × B} {g : U × C → D}
    (p : LDMI.Code o f) (q : LDMI.Code o g)
    {u : Whole.Route P B C} {v : Whole.Route Q B C} (e : h.Same u v) :
    h.Same (Whole.splice p q u) (Whole.splice p q v) := by
  rintro x y l ⟨a,z,i,b,t,r,s,rfl,rfl⟩
  exact ⟨a,z,_,b,t,e r,s,rfl,h.join _ _ _⟩

end Extends

end FastLDMI.Gate.Route
