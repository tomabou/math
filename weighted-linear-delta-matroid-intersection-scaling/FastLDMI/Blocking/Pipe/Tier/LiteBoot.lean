import FastLDMI.Blocking.Pipe.Tier.LitePlayback

/-! Initialize each physical stage and its address enumerator before every prefix trial and before the winning pull. -/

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
variable {rq : Room w.plan.slot} {limit W depth L₀ W₀ : ℕ}
    {σ : ℕ → X} {z : Layout I q} {μ : List X} {hs : List (Finset I)}
    {bill : Spool.Bill I} {xs : List P} {ys : List Q} {win : Bool}
    {ln : Memo.Link X I K} {cap : ℕ} {bids : List (Bid D I K)}

namespace Station
variable {g₀ : Pilot w rq hs} {u₀ : TrackList w rq L hs}
   {lower : Assembly I (Mail X I K)}


variable {π : Ports X} {width quota : ℕ} {R₀ Z₀ : Finset I}
    {result : Journal X (Receiver X I K ln.Queue) I K}
    {ans₀ : Arrival X I K ln.Queue} {rs₀ : List (Arrival X I K ln.Queue)}
    {first last : ln.Queue} {out₀ out₁ : List (Reply I K)}
    {strip : Sheet lower.stack} {out : Ending D ln} {loads : List Census}
def trainStart (w : Zone I X K) {q : Room w.plan.slot} (μ : List X) :
    {L : Finset I} → {hs : List (Finset I)} → (v : TrackList w q L hs) →
    Result (train w μ v).State
  | _,_,.last _ _ =>
    let d := enumerate w.plan.row w.sources
    ⟨(none,()),test1 + callWith 2 + d.cost + formNode 4 + produce 2⟩
  | L,H::_,.next b v =>
    let m := (w.atLive L).slab H
    let o := enumerate w.plan.row H
    let a := Sensor.start q H w.plan.base K
    let d := start m q μ
    let t := trainStart w μ v
    ⟨(none,a.value,none,none,d.value,none,none,t.value),
      installCost m q μ + callWith 2 + o.cost + callWith 4 + t.cost + localOps 8 1 20⟩

def boot (μ : List X) (g : Pilot w rq hs) (D : Type) : Result (engine μ g D).State :=
  let t := trainStart w μ g.body
  ⟨(none,(0,none),t.value),callWith 3+t.cost+localOps 6 1 10⟩

theorem trainStart_value (v : TrackList w rq L hs) :
    (trainStart w μ v).value = (train w μ v).init := by
  induction v with
  | last => rfl
  | next b v ih => simp only [trainStart,ih];rfl

theorem boot_value (μ : List X) (g : Pilot w rq hs) (D : Type) :
    (boot μ g D).value = (engine μ g D).init := by
  simp only [boot,trainStart_value];rfl

def cells (w : Zone I X K) := w.dex.len + w.dia.len + 1

theorem trainStart_time (μ : List X) (v : TrackList w rq L hs) :
    (trainStart w μ v).cost ≤ (hs.length+1)*(1500*cells w) := by
  induction v with
  | last =>
    have := enumerate_cost w.plan.row w.sources
    simp only [trainStart,cells,Zone.dex,Zone.dia,List.length_nil];scalar_charges
  | @next L H hs b v ih =>
    have t : installCost ((w.atLive L).slab H) rq μ ≤ 1300*cells w :=
      install_cost ..
    have z := enumerate_cost w.plan.row H
    rw [List.length_cons,add_mul,one_mul]
    simp only [trainStart,cells,Zone.dex,Zone.dia,localOps] at t ih ⊢
    simp only [add_mul,one_mul] at ih ⊢
    scalar_charges

theorem boot_time (μ : List X) (g : Pilot w rq hs) (D : Type) :
    (boot μ g D).cost ≤ (hs.length+1)*(1600*cells w) := by
  have u := trainStart_time μ g.body
  rw [add_mul,one_mul] at u ⊢
  have a := Nat.mul_le_mul_left hs.length (show 1500*cells w ≤ 1600*cells w by omega)
  have := show 0 < cells w from Nat.succ_pos _
  simp only [boot,localOps];scalar_charges

end Station

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

