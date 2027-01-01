import FastLDMI.Blocking.Pipe.Scalar.SendPrice

/-! One adaptive activation cycle consists of an early speculative dispatch and a dispatch of exactly the mandatory roots found by its replay. -/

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

def mandatory (x : Pulse n) :=
  bits (.conj (.read x.ask) (.zero x.pos))

theorem mandatory_eq (x : Pulse n) : mandatory x = ⟨urgent x,3+n*7⟩ := by
  unfold mandatory
  rw [bits_sweep]
  refine congrArg (fun s => Result.mk s (3+n*7)) ?_
  ext;simp [BitScript.run,urgent]

def early (y : Inquiry n N V W K) (A : Readout n I K) (x : Pulse n)
    (m : ℕ) : Result (Pulse n) :=
  let d := forecast A x.live x.ask x.pos y.table.group m
  let t := y.fresh d.value
  let z := replay A x.ask d.value t.value x
  ⟨z.value,fields 4+2*fetch1+callWith 6+d.cost+callWith 2+t.cost+
    callWith 5+z.cost+produce 1⟩

def late (y : Inquiry n N V W K) (A : Readout n I K) (x : Pulse n) : Result (Pulse n) :=
  let d := mandatory x
  let t := y.fresh d.value
  let z := replay A d.value d.value t.value x
  ⟨z.value,fields 4+callWith 1+d.cost+callWith 2+t.cost+callWith 5+z.cost+produce 1⟩

def cycle (y : Inquiry n N V W K) (A : Readout n I K) (x : Pulse n) (m : ℕ) :=
  let p := y.early A x m
  let q := y.late A p.value
  Result.mk q.value (callWith 4+p.cost+callWith 3+q.cost+produce 1)

theorem cycle_ok (g : Available ω₀ t δ) (a : Answers ω₀ χ)
    (e : Faithful A R χ x₀) (d : x₀.ask.Nonempty) :
    Round A R χ ω₀.table.group x₀
      (forecast A x₀.live x₀.ask x₀.pos ω₀.table.group x₀.ask.card).value
      (ω₀.early A x₀ x₀.ask.card).value (ω₀.cycle A x₀ x₀.ask.card).value := by
  refine ⟨forecast_ok e.bounded d,replay_ok e Subset.rfl (fresh_agrees g a _),?_⟩
  have f : Checked A R χ
      (forecast A x₀.live x₀.ask x₀.pos ω₀.table.group x₀.ask.card).value x₀
      (ω₀.early A x₀ x₀.ask.card).value := replay_ok e Subset.rfl (fresh_agrees g a _)
  simp only [cycle,late,mandatory_eq]
  exact confirm_ok f.faithful (fresh_agrees g a _)

end Inquiry

end Activation

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
