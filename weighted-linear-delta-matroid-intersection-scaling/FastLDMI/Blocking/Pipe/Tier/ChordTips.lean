import FastLDMI.Blocking.Pipe.Tier.LiteRestoration
import FastLDMI.Blocking.Pipe.Tier.LiteRooms

/-! # A single representative leaf of a union gate -/

open Finset LDMI
namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Chord
open Micro Arms.Dag Spool Control
open MM (Result)
noncomputable section

set_option synthInstance.maxSize 2000
variable {I K D : Type} [LinearOrder I] [Field K] [DecidableEq K]
    {T S U V L H : Finset I} {A : I → I → K}
    {i j k : I} {x : I → K} {χ φ ψ : I → I}
    {o : Arms.Dag.Order I} {r : Room o}
    {g : Circuit I} {e : Gate I} {a b n m : ℕ} {l : List ℕ}


/-- A present tip certifies one member. The absent tag certifies emptiness. -/
def Found (U : Finset I) : Option I → Prop
  | none => U = ∅
  | some i => i ∈ U

def tip (t : ℕ → Option I) : Gate I → Result (Option I)
  | .empty => ⟨none, readNode 0 + formNode 0 + produce 1⟩
  | .atom i => ⟨some i, readNode 1 + formNode 1 + produce 1⟩
  | .join a b =>
    let u := t a
    let v := t b
    ⟨u.or v, readNode 2 + 2*fetch1 + test1 + produce 1⟩

theorem tip_cost (t : ℕ → Option I) (e : Gate I) :
    (tip t e).cost ≤ 20 := by
  cases e <;> simp only [tip] <;> scalar_charges

def Tracks (g : Circuit I) (t : ℕ → Option I) :=
  ∀ i, i < g.length → Found (Circuit.eval g i) (t i)

theorem tip_ok {t : ℕ → Option I} (h : Tracks g t) (l : e.legal g.length) :
    Found (e.run (Circuit.eval g)) (tip t e).value := by
  cases e with
  | empty => rfl
  | atom i => exact mem_singleton_self _
  | join a b =>
    have x := h a l.1
    have y := h b l.2
    cases ha : t a with
    | none =>
      rw [ha] at x
      change Circuit.eval g a = ∅ at x
      simpa [tip,Gate.run,ha,x] using y
    | some i =>
      rw [ha] at x
      simp only [tip,ha,Gate.run]
      exact mem_union_left _ x

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Chord
