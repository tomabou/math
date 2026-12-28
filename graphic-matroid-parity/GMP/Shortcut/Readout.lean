import GMP.Shortcut.Run

/-!
# Reporting the cost of each attempted test

This observer retains the boundaries between consecutive tests.
Each trace includes its own binding and final guard. Joining the
traces recovers the complete observation, including on a miss.
-/

namespace GMP.Shortcut

open GMP.Execution

structure Readout where
  answer : Outcome
  parts : List (List Event)

def Readout.total (r : Readout) : Log Outcome := (r.answer,r.parts.flatten)

def inspect : List Check → GMP.Input → Readout
  | [], x => ⟨.inr x,[]⟩
  | f :: fs, x =>
    let a := f.eval x
    let events := a.2 ++ [.assign,.guard]
    if a.1.2 then ⟨.inl a.1.1.2,[events]⟩
    else
      let r := inspect fs a.1.1.1
      ⟨r.answer,events :: r.parts⟩

theorem inspect_spec (fs : List Check) (x : GMP.Input) :
    (inspect fs x).total = probe fs x := by
  induction fs generalizing x with
  | nil => rfl
  | cons f fs ih =>
    rw [inspect,probe]
    generalize f.eval x = a
    rcases a with ⟨⟨⟨y,m⟩,b⟩,es⟩
    cases b <;> simp [Readout.total,← ih]

theorem inspect_hit {fs : List Check} {x : GMP.Input} {a : Answer}
    (h : (inspect fs x).answer = .inl a) (p : GraphicCode) :
    (compile fs p).Executes x (a,(inspect fs x).parts.flatten) := by
  refine hit ?_ p
  rw [← inspect_spec,Readout.total,h]

theorem inspect_miss {fs : List Check} {x y : GMP.Input}
    (h : (inspect fs x).answer = .inr y) (p : GraphicCode) :
    (compile fs p).Executes x ((p.eval y).1,(inspect fs x).parts.flatten ++ (p.eval y).2) := by
  refine miss ?_ p
  rw [← inspect_spec,Readout.total,h]

/-- The separate counts printed by the command-line example add up to
the cost of the very same completed execution, for every continuation. -/
theorem inspect_cost {fs : List Check} {x : GMP.Input} {a : Answer}
    (h : (inspect fs x).answer = .inl a) (p : GraphicCode) :
    ∀ z, (compile fs p).Executes x z →
      z.1 = a ∧ z.2 = (inspect fs x).parts.flatten ∧
        z.2.length = ((inspect fs x).parts.map List.length).sum := by
  intro z run
  rw [((compile fs p).terminates x).unique run (inspect_hit h p)]
  exact ⟨rfl,rfl,List.length_flatten⟩

end GMP.Shortcut
