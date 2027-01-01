import FastLDMI.Blocking.Pipe.Tier.LiteHandle

/-! The new residual handle is built exactly once. When its numerator vanishes the scaled subtraction returns an existing handle. -/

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

theorem paid (z : K) :
    Row.spent w.plan.row b₀.area z ≤
      Parcel.surcharge rq (spend (I:=I) (X:=X) w.flag z) := by
  have t := b₀.blend w.plan.row
  simp only [Row.spent,Parcel.surcharge,spend,b₀.flag,Bool.true_and,decide_eq_true_eq]
  by_cases a : z = 0
  · rw [if_pos a];exact Nat.zero_le _
  rw [if_neg a,if_pos a];omega

def fee (x y : I → K) (k : I) := if y k = 0 then 0 else x k

def residual (x y : I → K) (k : I) : Result (I → K) :=
  if y k = 0 then ⟨y,directRow+test1+produce 1⟩
  else
    let r := b₀.applyScale y x (x k / y k)
    ⟨r.value,2*directRow+test1+arith1+callWith 4+r.cost+produce 1⟩

theorem residual_ok (x y : I → K) (k : I) :
    (b₀.residual x y k).value = Lane.residue x y k := by
  simp only [residual,Lane.residue,Lane.pivoting,Lane.waiting,later]
  split
  next a => simp [a]
  exact b₀.scale_ok ..

theorem residual_cost (x y : I → K) (k : I) :
    (b₀.residual x y k).cost ≤
      100 + Parcel.surcharge rq (spend (I:=I) (X:=X) w.flag (fee x y k)) := by
  simp only [residual,fee,directRow]
  split
  · scalar_charges
  have h := b₀.scale_cost y x (x k/y k)
  have e : Row.spent w.plan.row b₀.area (x k / y k) ≤ Row.spent w.plan.row b₀.area (x k) := by
    by_cases f : x k = 0
    · simp [f]
    simp only [Row.spent,f,if_false];split <;> omega
  have t := b₀.paid (x k)
  scalar_charges

def delta (x y : I → K) : Result (K × (I → K)) :=
  let z := quotient w.plan.row w.H x y
  let r := b₀.applyScale x y z.value
  ⟨(z.value,r.value),2*callWith 4+z.cost+r.cost+produce 2⟩

theorem delta_ok (x y : I → K) :
    (b₀.delta x y).value =
      (slope w.plan.row w.H x y,reduce w.plan.row w.H x y) := by
  simp only [delta,quotient_ok,b₀.scale_ok,reduce]

theorem delta_cost (x y : I → K) :
    (b₀.delta x y).cost ≤ 240*rq.term+
      Parcel.surcharge rq (spend (I:=I) (X:=X) w.flag (b₀.delta x y).value.1) := by
  have t := quotient_cost w.plan.row w.H x y
  have h := b₀.scale_cost x y (quotient w.plan.row w.H x y).value
  have e := b₀.paid (quotient w.plan.row w.H x y).value
  have n := b₀.small
  simp only [delta];scalar_charges


end Stage

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

