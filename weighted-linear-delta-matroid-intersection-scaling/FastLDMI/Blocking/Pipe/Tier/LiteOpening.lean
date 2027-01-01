import FastLDMI.Blocking.Pipe.Tier.LiteDeposit

/-! Read both directory representatives and capture the opening choice before the next modification of the public relation. -/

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
local notation "Pk" => Packet I X K
local notation "Sh" => Shipment I X K
local notation "Ta" => ActiveTape X I K
local notation "Cu" => Cursor I X K
local notation "Mk" => Stroke I X K
local notation "Ml" => Mail X I K
local notation "Tb" => TaskB I X K
local notation "Fa" => Face I X K
local notation "Ps" => List (Option I)

variable {l₀ : Locker q I K} {l₁ : Locker rq I K}
    {slot : Station rq I K} {tag₀ : Option X} {sk : Bool} {loan : Option (X × X)}
    {b₀ : Stage w rq} {t₀ : Duty I X K} {gear : Gear I X K}
local notation "Gr" => Gear I X K
local notation "Du" => Duty I X K
local notation "Sc" => Scene I X K
local notation "Tr" => Trail I X K
local notation "Hook₀" => Hook I X K

namespace Parcel

local notation "Pc" => Parcel q I K

def route (c : Machine I X) (u : Locker q I K) (p : Du) (cold : X → Option I) (a b : X)
    (ap bp : Option X) : Pc :=
  let i := ap.getD a
  let j := bp.getD b
  let t := Gear.walk p true j ap (u.val i) (.tie i j .stop)
  ⟨t,u,cold,[cold i],[.beginAt p.scene.left (p.scene.right c)
    (.proxy a b i j)],pause⟩

def choose (c : Machine I X) (u : Locker q I K) (p : Du) (cold : X → Option I) :
    Result Pc :=
  let a := p.scene.left
  let b := p.scene.right c
  let ap := u.proxy a
  let bp := u.proxy b
  let same := u.key a = u.key b
  let y :=
    if same then
      Parcel.mk (.swallow p 0 ∅) u cold [] [.beginAt a b .same] pause
    else if bp.value = none then
      if ap.value = none then Parcel.mk (.read p) u cold [] [.beginAt a b .clear] pause
      else route c u p cold b a bp.value ap.value
    else route c u p cold a b ap.value bp.value
  ⟨y,localOps 25 12 6+2*directKey+2*callWith 2+ap.cost+bp.cost+
    3*formNode 4+formNode 8+2*push1⟩

theorem choose_cost (c : Machine I X) (u : Locker q I K) (p : Du)
    (cold : X → Option I) :
    Fast (choose c u p cold) := by
  have r := u.proxy_cost p.scene.left
  have t := u.proxy_cost (p.scene.right c)
  have := q.one
  apply Fast.short
  simp only [choose,localOps,directKey]
  scalar_charges

theorem replace_ok (c : Machine I X) (M : Ta) (a : X) :
    (c.proxy M a).getD a = c.replace M a := rfl

theorem choose_ok (w : Zone I X K) {rq : Room w.plan.slot} {u : Locker rq I K}
    (h : u.Stores M) (cold : X → Option I) (ps : Ps) (p : Tb) :
    Responds w cold ps (.start p M) (choose w.plan u (Duty.pack w.H p) cold).value := by
  have i : (Duty.pack w.H p).scene.left = p.face.left := Scene.left_ok .. 
  have j : (Duty.pack w.H p).scene.right w.plan = p.face.right w.plan := Scene.right_ok .. 
  simp only [Responds,rawNext,rawKeys,paidStroke,giveOut,choose,route,h.key,h.val,i,j,
    h.proxy,replace_ok,chooseB,chosenBits,opening,relayB,launchB,onExit]
  split
  · exact ⟨_,rfl,⟨rfl,h,rfl,rfl,rfl⟩⟩
  split
  · split <;> exact ⟨_,rfl,⟨rfl,h,rfl,rfl,rfl⟩⟩
  exact ⟨_,rfl,⟨rfl,h,rfl,rfl,rfl⟩⟩


end Parcel

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

