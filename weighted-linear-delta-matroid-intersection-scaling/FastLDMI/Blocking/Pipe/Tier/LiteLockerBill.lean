import FastLDMI.Blocking.Pipe.Tier.LiteMeter

/-! The directory is transferred at every locker mutation. In the two-step instructions the second call receives the exact resulting directory. -/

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
variable {G C E C₁ E₁ : Finset I} {κ κ₁ : Option I}
    {st₁ : Station rq I K} {p₁ : Physical I X K}
    {u₁ : Locker rq I K} {m₀ : Station.Inbox I K}
namespace Credit

def Update (u : Locker q I K) (r : Result (Locker q I K)) :=
  Linear u.names r.value.names r.cost

def Post (u : Locker q I K) (r : Result (Parcel q I K)) :=
  Linear u.names r.value.locker.names r.cost

theorem post_of (u : Locker q I K) {r : Result (Locker q I K)}
    (h : Update u r) {z : Result (Parcel q I K)} (v : z.value.locker.names = r.value.names)
    (s : r.cost ≤ z.cost) : Post u z := by
  unfold Post
  rw [v]
  exact Linear.add h s

theorem combine_ok (u : Locker q I K) (a b : X) : Update u (u.combine a b) := by
  refine (Linear.fuse u.names a b).add ?_
  simp only [Locker.combine];omega

theorem place_ok (u : Locker q I K) (e : X) (xs : List X) (x : I → K) (z : Bool) :
    Update u (u.place e xs x z) := by
  refine (Linear.reset u.names e z).add ?_
  simp only [Locker.place];omega

theorem admit_ok (u : Locker q I K) (e : X) (x : I → K) : Update u (u.admit e x) := by
  unfold Locker.admit
  split
  · exact Linear.noop .. 
  exact Linear.add (place_ok u e u.spare x false) (by dsimp only;omega)

theorem packet_ok (u : Locker q I K) (l : (Packet I X K)) : Update u (u.packet l) := by
  refine Linear.add (Linear.chain (admit_ok u l.a l.x)
    (admit_ok (u.admit l.a l.x).value l.b l.y)) ?_
  simp only [Locker.packet];omega

theorem refund_ok (u : Locker q I K) (r : Option (X × X)) : Update u (Parcel.refund u r) := by
  cases r with
  | none => exact Linear.noop ..
  | some p => exact Linear.add (combine_ok u p.1 p.2) (by simp only [Parcel.refund];omega)

theorem install_ok (u : Locker q I K) (e a : X) (x : I → K) (t : K) :
    Update u (Parcel.install u e a x t) := by
  have h := place_ok u e u.spare.tail x true
  simp only [Parcel.install]
  split
  · exact Linear.add (Linear.chain h (combine_ok (u.place e u.spare.tail x true).value e a))
      (by dsimp only;omega)
  exact Linear.add h (by dsimp only;omega)


end Credit

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

