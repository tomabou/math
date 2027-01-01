import FastLDMI.Blocking.Pipe.Tier.LiteAscendLaw

/-! Immutable packed row handles. Semantic coordinates are the read view of the handle. The two preservation lemmas justify passing this view to another operation without reconstructing any pages. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite
open Finset LDMI Micro Arms.Dag Spool
open MM (Result)
open Control
noncomputable section
variable {I X Y K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {T S L H U V : Finset I} {F Z : Finset X} {A B : I → I → K}
    {i j k : I} {a b e : X} {x y : I → K} {φ ψ : I → I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X} {c : Machine I X}
    {m n t u v : ℕ}

variable [Fintype I] [Fintype X] {w : Zone I X K}
    {q : Room d} {s : Domain I} {D P Q R J : Type}
    {p : Driver I P Q R} {st : R} {g : P → R} {r : R} {ep : Pulse I Q}

open Flow
variable {rq : Room w.plan.slot} {σ : X → X} {l : Packet I X K} {sl : Lane I K}
    {f₀ : Face I X K} {ctx : TrailB I X K} {h₀ : Hook I X K}
    {M M₁ : ActiveTape X I K} {s₀ : TaskB I X K} {src dst : Cursor I X K}
    {p₀ : Physical I X K} {msg : Mail X I K} {tk : Chit I X K}
    {cell : Shipment I X K} {cold : X → Option I} {ps : List (Option I)}
    {μ : List X} {j₀ : Pulse I (Mail X I K)}

variable {l₀ : Locker q I K} {l₁ : Locker rq I K}
    {slot : Station rq I K} {tag₀ : Option X} {sk : Bool} {loan : Option (X × X)}
    {b₀ : Stage w rq} {t₀ : Duty I X K} {gear : Gear I X K}

namespace Stage
variable (b₀ : Stage w rq)

def wipe (U : Finset I) (x : I → K) : Result (I → K) :=
  let y := Row.clear w.plan.row b₀.area b₀.level U (Row.ofRow b₀.area x)
  ⟨Row.read b₀.area y.value,callWith 5+y.cost+produce 1⟩

theorem wipe_ok (h : U ⊆ w.H) (x : I → K) :
    (b₀.wipe U x).value = erase U x := by
  have e : U ⊆ b₀.area.tile b₀.level := b₀.tile ▸ h
  simp only [wipe,Row.clear_eq b₀.valid e,Row.read_ok b₀.valid]

theorem wipe_kept (h : U ⊆ w.H) (x : I → K) :
    Row.ofRow b₀.area (b₀.wipe U x).value =
      (Row.clear w.plan.row b₀.area b₀.level U (Row.ofRow b₀.area x)).value := by
  have e : U ⊆ b₀.area.tile b₀.level := b₀.tile ▸ h
  rw [b₀.wipe_ok h,Row.clear_eq b₀.valid e]

theorem wipe_cost (U : Finset I) (x : I → K) :
    (b₀.wipe U x).cost ≤ 150*rq.term := by
  have := Row.clear_cost w.plan.row b₀.area b₀.level U (Row.ofRow b₀.area x)
  have := b₀.width
  have := b₀.dimensions
  simp only [wipe];scalar_charges

def applyScale (x y : I → K) (z : K) : Result (I → K) :=
  let v := Row.blend w.plan.row b₀.area (Row.ofRow b₀.area x) (Row.ofRow b₀.area y) z
  ⟨Row.read b₀.area v.value,callWith 5+v.cost+produce 1⟩

theorem scale_ok (x y : I → K) (z : K) :
    (b₀.applyScale x y z).value = y - z • x := by
  simp only [applyScale,Row.blend_ok b₀.valid,Row.read_ok b₀.valid]

theorem scale_kept (x y : I → K) (z : K) :
    Row.ofRow b₀.area (b₀.applyScale x y z).value =
      (Row.blend w.plan.row b₀.area (Row.ofRow b₀.area x) (Row.ofRow b₀.area y) z).value :=
  by rw [b₀.scale_ok,Row.blend_ok b₀.valid]

theorem scale_cost (x y : I → K) (z : K) :
    (b₀.applyScale x y z).cost ≤ 32 + Row.spent w.plan.row b₀.area z := by
  have := Row.blend_cost w.plan.row b₀.area (Row.ofRow b₀.area x) (Row.ofRow b₀.area y) z
  simp only [applyScale,Row.spent];scalar_charges

def support (x : I → K) := (Row.ofRow b₀.area x).bits.test (b₀.level+1)

theorem support_ok (x : I → K) :
    (b₀.support x).value = false ↔ spot w.plan.row w.live x = none := by
  rw [b₀.suffix]
  exact Row.diagnose b₀.valid .. 

theorem support_cost (x : I → K) : (b₀.support x).cost ≤ 32*rq.term := by
  have := b₀.depth
  simp only [support,Report.test]
  scalar_charges


end Stage

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

