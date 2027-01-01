import FastLDMI.Blocking.Pipe.Scalar.SolvePrice

/-! The slab includes sources, local positive cursors and previously crossing columns. Sources and forbidden positions never ask an oracle question. -/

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

def near (P S : Finset (Fin n)) (p : CursorMap n) :=
  (P \ S).filter (fun i => p i ≠ 0)

def distant (P S : Finset (Fin n)) (p : CursorMap n) :=
  (P \ S).filter (fun i => p i = 0)

def start (P S : Finset (Fin n)) (p q : CursorMap n) : Pulse n :=
  ⟨S ∪ near P S p ∪ (distant P S p).filter (fun i => q i ≠ 0),near P S p,p,q⟩

def farJobs (P S : Finset (Fin n)) (p : CursorMap n) :=
  bits (.conj (.read P) (.conj (.invert (.read S)) (.zero p)))

theorem farJobs_eq (P S : Finset (Fin n)) (p : CursorMap n) :
    farJobs P S p = ⟨distant P S p,3+n*10⟩ := by
  unfold farJobs
  rw [bits_sweep]
  refine congrArg (fun s => Result.mk s (3+n*10)) ?_
  ext;simp [BitScript.run,distant,and_assoc]

def prepare (P S : Finset (Fin n)) (p q : CursorMap n) : Result (Pulse n) :=
  let a := bits (.conj (.read P) (.conj (.invert (.read S)) (.nonzero p)))
  let y := bits (.disj (.read S) (.conj (.read P) (.disj (.nonzero p) (.nonzero q))))
  ⟨⟨y.value,a.value,p,q⟩,2*callWith 3+a.cost+y.cost+produce 4⟩

theorem prepare_eq (P S : Finset (Fin n)) (p q : CursorMap n) :
    prepare P S p q = ⟨start P S p q,29+n*22⟩ := by
  unfold prepare
  simp only [bits_sweep,BitScript.size]
  simp only [start,Result.mk.injEq,Pulse.mk.injEq,MM.loopCost]
  refine ⟨⟨?_,?_,trivial,trivial⟩,by scalar_charges⟩
  · ext;simp [BitScript.run,near,distant];tauto
  · ext;simp [BitScript.run,near,and_assoc]

end Inquiry

end Activation

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
