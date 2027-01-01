import FastLDMI.Blocking.Pipe.Scalar.Transcript

/-! Build independent writable arrays before the replay so the old masks remain available for reading and for crossing queries. -/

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

def copyBits (F : Finset (Fin n)) := bits (.read F)

theorem copyBits_eq (F : Finset (Fin n)) : copyBits F = ⟨F,3+n*4⟩ := by
  unfold copyBits
  rw [bits_sweep]
  refine congrArg (fun s => Result.mk s (3+n*4)) ?_
  ext;simp [BitScript.run]

def copyPulse (x : Pulse n) : Result (Pulse n) :=
  let y := copyBits x.live
  let t := copyBits x.ask
  let a := clone x.pos
  let b := clone x.cross
  ⟨⟨y.value,t.value,a.value,b.value⟩,fields 4+4*callWith 1+
    y.cost+t.cost+a.cost+b.cost+produce 4⟩

theorem copyPulse_eq (x : Pulse n) : copyPulse x = ⟨x,37+n*16⟩ := by
  simp only [copyPulse,copyBits_eq,clone_eq,Result.mk.injEq,true_and]
  scalar_charges

def replay (A : Readout n I K) (L D : Finset (Fin n)) (θ : CursorMap n)
    (x : Pulse n) : Result (Pulse n) :=
  let v := lane n true
  let t := copyPulse x
  let y := stride (ballot A L D θ) v.value t.value
  ⟨y.value,callWith 2+v.cost+callWith 1+t.cost+callWith 3+y.cost+produce 1⟩

abbrev Replayed (A : Readout n I K) (R : Finset (Fin n)) (χ : CursorMap n)
    (L D : Finset (Fin n)) (x y : Pulse n) := Transcript A R χ L D x univ y

theorem replay_ok (a : Faithful A R χ x₀) (l : L ⊆ x₀.ask) (t : Agrees D θ χ) :
    Replayed A R χ L D x₀ (replay A L D θ x₀).value := by
  simp only [replay,copyPulse_eq,Replayed]
  refine upward (step:=ballot A L D θ) (inv:=Transcript A R χ L D x₀)
    (fun i _ _ h v => v.next h l t) x₀ ?_
  exact ⟨a,Shift.refl ..,fun _ _ => Same.refl ..,fun _ e => (notMem_empty _ e).elim⟩

end Activation

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
