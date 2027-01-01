import FastLDMI.Blocking.Pipe.Scalar.StridePrice

/-! Read an individual entry of a diagonal tile. Masks encode precisely the rows still considered possible by the current pass. -/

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

structure Readout (n : ℕ) (I K : Type) where
  atRow : Fin n → I
  data : LocalData I K

namespace Readout

variable (d : Readout n I K) [LinearOrder I] [Fintype I]

def shallow (z : ℕ) := ∀ j, (d.data.terms (d.atRow j)).length ≤ z

def cell (j i : Fin n) :=
  let x := d.atRow j
  let y := d.atRow i
  d.data.base x y + ((d.data.terms x).map (fun p => p.1 y * p.2 x)).sum

def yes (F : Finset (Fin n)) (j i : Fin n) := i ∈ F ∧ d.cell j i ≠ 0

def check (F : Finset (Fin n)) (j i : Fin n) : Result Bool :=
  if i ∈ F then
    let x := d.atRow j
    let y := d.atRow i
    let g := dotRead x y (d.data.base x y) (d.data.terms x)
    ⟨decide (g.value ≠ 0),fetch1+test1+fields 4+5*fetch1+callWith 4+g.cost+test1+produce 1⟩
  else ⟨false,fetch1+test1+produce 1⟩

@[simp] theorem check_true (F : Finset (Fin n)) (j i : Fin n) :
    (d.check F j i).value = true ↔ d.yes F j i := by
  by_cases t : i ∈ F <;> simp [check,t,yes,cell,dotRead_value]

theorem check_time (F : Finset (Fin n)) (j i : Fin n) (a : d.shallow m) :
    (d.check F j i).cost ≤ 36*(m+1) := by
  have b := a j
  simp only [check]
  split <;> simp only [dotRead_time] <;> scalar_charges

end Readout

structure Find (n : ℕ) where
  pos : ℕ
  left : ℕ
  dest : Option (Fin n)

end Activation

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
