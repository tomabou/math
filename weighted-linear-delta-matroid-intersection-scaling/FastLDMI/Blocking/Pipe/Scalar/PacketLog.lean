import FastLDMI.Blocking.Pipe.Scalar.PaidMark

/-! Above the lane grammar each header either skips a known comparison or consumes one parse tree. A real failure repaints the true labels. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
noncomputable section
variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {T S L H U V : Finset I} {F Z : Finset X} {A B : I → I → K}
    {i k : I} {a b e : X} {x y : I → K} {φ ψ : I → I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X}
    {c : Machine I X}

variable [Fintype I] [Fintype X] {w : Zone I X K}
    {P Q R J B₁ B₂ : Type} {m n t u : ℕ}
    {f : P → Q} {g : P → R} {h : P → J}

variable {st st₀ st₁ st₂ : List (Stroke I X K)} {out₀ out₁ out₂ : List (Reply I K)}
    {p q : PathLog I X K} {mem : Memo X I K}
    {ord : I → X} {r r' : Reply I K} {π : Plan I K}
variable {d₁ d₂ d₃ : DuelLog I X K} {u v : Sides I} {z : FlatLog I X K}
    {loan : Option (X × X)} {split : ForkData I X K}
inductive PacketLog (I X K : Type)
  | skip (j : Packet I X K)
  | play (j : Packet I X K) (d : DuelLog I X K)

abbrev RecordState (I X K : Type) := Memo X I K × (I → I)
abbrev RecordOut (I X K : Type) := RecordState I X K × List (Reply I K)

namespace PacketLog
def strokes : PacketLog I X K → List (Stroke I X K)
  | .skip j => [.issue j false]
  | .play j d => .issue j true :: d.strokes

def answers : PacketLog I X K → List (Reply I K)
  | .skip _ => []
  | .play _ d => d.answers

def valid : PacketLog I X K → Prop
  | .skip _ => True
  | .play _ d => d.valid

def admit (m : Memo X I K) (a : X) (x : I → K) :=
  if a ∈ m.used then m else m.add a x

def putPacket (m : Memo X I K) (j : Packet I X K) :=
  admit (admit m j.a j.x) j.b j.y

def repaint (T : Finset I) (ψ : I → I) (z : Choice I X K) : RecordState I X K × Reply I K :=
  let ψ' := match z.2 with
    | .loss W => over T ψ W
    | .win _ => ψ
  ((z.1,ψ'),z.2)

def eval (A : I → I → K) (T L : Finset I) (ord : I → X) :
    PacketLog I X K → RecordState I X K → RecordState I X K × Reply I K
  | .skip j,m =>
    let b := putPacket m.1 j
    ((b,m.2),.loss (b.hold j.b))
  | .play j d,m =>
    repaint T m.2 (d.eval A T L ord m.2 (putPacket m.1 j) (∅,∅))

theorem parse {p q : PacketLog I X K} (h : p.valid) (g : q.valid)
    (e : p.strokes ++ st₁ = q.strokes ++ st₂)
    (f : p.answers ++ out₁ = q.answers ++ out₂) :
    p = q ∧ st₁ = st₂ ∧ out₁ = out₂ := by
  cases p <;> cases q <;> simp [strokes,answers] at e f
  · obtain ⟨rfl,rfl⟩ := e
    exact ⟨rfl,rfl,f⟩
  obtain ⟨rfl,e⟩ := e
  obtain ⟨rfl,t,k⟩ := DuelLog.parse h g e f
  exact ⟨rfl,t,k⟩
end PacketLog

def runPackets (A : I → I → K) (T L : Finset I) (ord : I → X) :
    List (PacketLog I X K) → RecordState I X K → RecordOut I X K
  | [],m => (m,[])
  | d::ds,m =>
    let t := d.eval A T L ord m
    let r := runPackets A T L ord ds t.1
    (r.1,t.2::r.2)

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
