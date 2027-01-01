import FastLDMI.Blocking.Pipe.Tier.LiteArrivalBill

/-! Directory accounting for row installation, branching and orientation. -/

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

theorem low_ok (b : Stage w rq) (u : Locker rq I K) (p : (Duty I X K))
    (c : X → Option I) (l : Mini I K) (a : X) :
    Post u (Parcel.low b u p c l a) := by
  simp only [Parcel.low]
  split
  · exact Linear.noop ..
  exact post_of u
    (place_ok u (u.spare.headD a) u.spare.tail (b.wipe l.right.bits l.x).value false)
      rfl (by dsimp only;omega)

theorem bottom_ok (b : Stage w rq) (u : Locker rq I K) (p : (Duty I X K))
    (c : X → Option I) : Post u (Parcel.bottom b u p c) := by
  simp only [Parcel.bottom]
  split
  · exact Linear.noop ..
  exact low_ok ..

theorem branch_ok (b : Stage w rq) (u : Locker rq I K) (c : X → Option I)
    (p : (Duty I X K)) (k : I) : Post u (Parcel.branch b u c p k) := by
  simp only [Parcel.branch]
  split
  next j _ =>
    exact post_of u (place_ok u (u.spare.headD j.a) u.spare.tail
      (b.residual j.x j.y k).value false) rfl (by simp only [Parcel.rootFork];omega)
  next l a _ =>
    simp only [Parcel.sideFork]
    split
    · exact Linear.noop ..
    exact post_of u (place_ok u (u.spare.headD a) u.spare.tail
      (b.residual (b.wipe l.right.bits l.x).value (w.paid l.j) k).value false)
        rfl (by dsimp only;omega)

theorem flat_ok (l : Stage w rq) (u : Locker rq I K) (p : (Duty I X K))
    (c : X → Option I) (a b : X) :
    Post u (Parcel.flat l u p c a b) := by
  simp only [Parcel.flat]
  split
  · exact post_of u (combine_ok u a b) rfl (by dsimp only;omega)
  let d := l.delta (u.val a) (u.val b)
  exact post_of u (install_ok u (u.spare.headD a) b d.value.2 d.value.1) rfl
    (by dsimp only [d];omega)

theorem render_ok (l : Stage w rq) (u : Locker rq I K) (c : X → Option I) (ps : (List (Option I)))
    (g : (Gear I X K)) {r : Result (Parcel rq I K)} (t : Parcel.render l u c ps g = some r) :
    Post u r := by
  cases g <;> simp only [Parcel.render] at t <;> cases t
  · exact choose_ok ..
  · exact branch_ok ..
  · exact bottom_ok ..
  · exact flat_ok ..
  · exact walk_ok ..
  · exact pop_ok ..
  · exact confirm_ok ..
  exact ascend_ok ..


end Credit

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

