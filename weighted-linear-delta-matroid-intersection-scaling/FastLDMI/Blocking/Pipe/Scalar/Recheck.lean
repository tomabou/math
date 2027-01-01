import FastLDMI.Blocking.Pipe.Scalar.Start

/-! The slab pass first runs a survey at the old earlier-block cursors, then resolves local dependencies. It returns updated cursors for every possible ordinary column. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
open MM (Result Bound tabulate Mat)
open Control
noncomputable section

namespace Numeric
variable {I X Y V W D K : Type} [Field K] [DecidableEq K] 
    {a b c i j k n t m r ε δ G C : ℕ}
    {g : Curve.Shape} {x : Curve.Schedule} {s : MM.Seed} {d : Curve.Sizes}

namespace Activation
variable {U F S D T R J H : Finset (Fin n)} {u v y z : Fin n}
  {p q f w b h e : CursorMap n} {links : Fin n → Option (Fin n)}

variable {r₀ r₁ : Refund n}

variable [LinearOrder I] [Fintype I] {A : Readout n I K} {a₀ a₁ : Find n}

variable {x₀ x₁ x₂ : Pulse n} {χ θ δ₀ : CursorMap n} {L : Finset (Fin n)}

open Pointer
variable {N : ℕ}

namespace Inquiry

variable {ω₀ : Inquiry n N V W K}

variable {P : Finset (Fin n)}

def Admissible (y : Inquiry n N V W K) (P S : Finset (Fin n)) (p q χ : CursorMap n) :=
  ∀ i ∈ distant P S p, χ i ≤ q i ∧ q i ≤ y.steps

def recheck (y : Inquiry n N V W K) (A : Readout n I K) (P S : Finset (Fin n))
    (p q : CursorMap n) : Result (Pulse n) :=
  let d := farJobs P S p
  let t := y.send d.value q
  let x := prepare P S p t.value
  let z := y.solve A x.value
  ⟨z.value,callWith 3+d.cost+callWith 3+t.cost+callWith 4+x.cost+
    callWith 3+z.cost+produce 1⟩

theorem recheck_value (y : Inquiry n N V W K) (A : Readout n I K) (P S : Finset (Fin n))
    (p q : CursorMap n) :
    (y.recheck A P S p q).value =
    (y.solve A (start P S p (y.send (distant P S p) q).value)).value := by
  simp only [recheck,farJobs_eq,prepare_eq]

theorem survey_truth (g : Available ω₀ t δ) (a : Answers ω₀ χ)
    (d : ω₀.Admissible P S p q χ) :
    Agrees (distant P S p) (ω₀.send (distant P S p) q).value χ :=
  send_agrees g a (fun i e => (d _ e).1) (fun i e => (d _ e).2)

theorem stable_all (a : Stable A R χ (start P S p θ) x₁)
    (b : Agrees (distant P S p) θ χ) (d : u ∈ P \ S) : Confirm A R χ x₁ u := by
  by_cases z : p u = 0
  · have m : u ∉ (start P S p θ).ask := fun e => (mem_filter.mp e).2 z
    refine Confirm.same ?_ (a.shift.same u m)
    exact ⟨fun _ => b _ (mem_filter.mpr ⟨d,z⟩),fun y => (y z).elim⟩
  exact a.shift.close _ (mem_filter.mpr ⟨d,z⟩) (by simp [a.done])

theorem recheck_stable (g : Available ω₀ t δ) (a : Answers ω₀ χ)
    (d : ω₀.Admissible P S p q χ) (v : Ground A R χ P S p) (h : 0 < n) :
    Stable A R χ (start P S p (ω₀.send (distant P S p) q).value)
      (ω₀.recheck A P S p q).value := by
  rw [recheck_value]
  exact solve_ok g a (v.valid (survey_truth g a d)) h

end Inquiry

end Activation

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
