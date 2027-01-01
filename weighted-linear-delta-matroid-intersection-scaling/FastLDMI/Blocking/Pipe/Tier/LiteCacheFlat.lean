import FastLDMI.Blocking.Pipe.Tier.LiteCacheLow

/-! The two direct reads for a flat pivot use the settled table. Any new row is installed as a warm value while preserving the associated record. -/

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
namespace Station

def residentFlat (l : Stage w rq) (m : Inbox I K) (u : Locker rq I K) (p : (Duty I X K))
    (cold : X → Option I) (a b : X) : Result (Parcel rq I K) :=
  let d := l.delta (peekRow l.area m u cold a) (peekRow l.area m u cold b)
  let v := l.support d.value.2
  let z := spend (I:=I) (X:=X) w.flag d.value.1
  let cost := Parcel.flatOps + d.cost+v.cost
  if v.value = false then
    let k := u.combine a b
    ⟨⟨.confirm p ∅,k.value,cold,[],[.flat a b none],z⟩,cost+k.cost⟩
  else
    let e := u.spare.headD a
    let k := Parcel.install u e b d.value.2 d.value.1
    let t := Gear.walk p false e none (k.value.val a) (.tie a e (.tie a b .stop))
    let f := warm cold e
    let m := Stroke.flat a b (some (e,d.value.2,decide (d.value.1 = 0)))
    ⟨⟨t,k.value,f,[f a],[m],z⟩,cost+k.cost⟩


theorem pack_install_val (u : Locker q I K) (cold : X → Option I) (e a : X)
    (x : I → K) (k : K) :
    (Parcel.install (masked cold u) e a x k).value =
      masked (warm cold e) (Parcel.install u e a x k).value := by
  simp only [Parcel.install,masked_place]
  split <;> rfl

theorem pack_install_cost (u : Locker q I K) (cold : X → Option I) (e a : X)
    (x : I → K) (k : K) :
    (Parcel.install (masked cold u) e a x k).cost =
      (Parcel.install u e a x k).cost := by
  simp only [Parcel.install,masked_place]
  split <;> rfl

theorem pack_flat (l : Stage w rq) (u : Locker rq I K) (c : X → Option I) (ps : (List (Option I)))
    (p : (Duty I X K)) (a b : X) (v : holds l.toLayout w.matrix m₀ C)
    (h : Draw w.matrix C u.val c a) (r : Draw w.matrix C u.val c b) :
    residentFlat l m₀ (masked c u) p c a b = pack c ps (Parcel.flat l u p c a b) := by
  have e : (masked c u).spare = u.spare := rfl
  simp only [residentFlat,peek_ok l.toLayout v h,peek_ok l.toLayout v r,Parcel.flat,
    e,pack_install_val,pack_install_cost]
  split <;> rfl


end Station

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

