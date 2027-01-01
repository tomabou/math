import FastLDMI.Blocking.Pipe.Tier.CircuitSweep

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire
open Finset LDMI Micro Arms.Dag Spool
open MM (Result)
open Control
noncomputable section
set_option synthInstance.maxSize 1800

variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {T S L H U V W : Finset I} {F Z : Finset X} {A B : I → I → K}
    {i j k : I} {a b e : X} {x y : I → K} {φ ψ χ : I → I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X} {c : Machine I X}
    {m n t u v l r : ℕ}

variable {p p' p'' : Pad I} {R R' R'' : Frame I}

variable {q : Room d} {s : Table q I K} {b₀ b₁ : Memo X I K}
    {Y G : Type} {P : Pad I → Y → Prop} {Q : Pad I → G → Prop}
    {z : Result (Table q I K × Y)}

variable [Fintype X]

variable {xx yy : List (Ack I K)} {rs rt : List (Reply I K)}
    {ord : I → X} {rx : Ack I K} {ry : Reply I K}
    {π : Option (Plan I K)} {τ : Option (LayoutPlan I K)}
    {f : ForkData I X K} {w : Option (X × (I → K))}

variable {ij : ℕ × ℕ} {uv : Sides I}

variable {α β γ : Panel I}

variable [Fintype I]

variable {st : Stage q I K} {val : RecordState I X K}
    {ps : List (PacketLog I X K)} {qs : List (Turn I X K)}

variable {w₀ : Zone I X K} {hs : List (Finset I)} {zs : List (Slip I X K)}
    {D : Type} {bs : List (Bid D I K)} {resolution : Resolution D I K}
    {strip : Compact I X K}


def finish (α : Panel I) : Pick D I K → Result (Lite.Chart D I K)
  | none =>
    ⟨⟨α.pad.board,α.refs,none⟩,test1+fields 3+formNode 3+produce 1⟩
  | some (b,p) =>
    let r := sweep p α.refs
    ⟨⟨α.pad.board,r.value,some (b,p)⟩,
      readNode 1 + fields 5 + callWith 2 + r.cost + formNode 3 + produce 1⟩

structure Closed (A : I → I → K) (S L : Finset I) (φ ψ : I → I)
    (winner : Option (Hit D I K)) (r : Result (Lite.Chart D I K)) (n time : ℕ) : Prop where
  encodes : r.value.Encodes A S L φ ψ winner
  size : r.value.size ≤ n
  cost : r.cost ≤ time

theorem finish_ok {winner : Option (Hit D I K)} {o : Pick D I K}
    (h : α.Ok A S L φ)
    (v : Picked (α.frame S L φ (L \ S)) α.pad o (winner.map (fun t => (t.request,t.plan))))
    (g : (α.frame S L φ (L \ S)).Admits ψ)
    (f : ∀ t, winner = some t → Pipe.Fits A S L t.plan)
    (m : ∀ t, winner = some t → RestorePlan.words t.plan ≤ n) :
    Closed A S L φ ψ winner (finish α o) (α.size+2*n) (1000*(n+1)) := by
  cases winner with
  | none =>
    simp only [Option.map_none] at v
    cases v
    refine ⟨⟨⟨α.pad.sound,?_,?_⟩,h.groups,fun χ a b => ⟨g χ ⟨a,b⟩,.inl ⟨rfl,rfl⟩⟩⟩,?_,?_⟩
    · simp only [finish,α.pad.counted];exact h.live
    · simp [finish]
    · simp [finish,Lite.Chart.size,α.pad.counted,Panel.size]
    simp only [finish];scalar_charges
  | some t =>
    simp only [Option.map_some] at v
    cases v with
    | @some b x y u =>
      obtain ⟨r,k,j⟩ := trace_ok u (f t rfl) h
      have w := u.length.le.trans (m t rfl)
      obtain ⟨l,c⟩ := sweep_cost x α.refs
      refine ⟨⟨⟨α.pad.sound,?_,?_⟩,k.groups,?_⟩,?_,?_⟩
      · simp only [finish,α.pad.counted];exact k.live
      · intro b' q e
        simp only [finish,Option.some.injEq,Prod.mk.injEq] at e
        rw [←e.2];exact u.valid
      · intro χ a d
        exact ⟨g χ ⟨a,r.keep _ d⟩,.inr ⟨t,x,rfl,rfl,j χ ⟨a,d⟩⟩⟩
      · simp only [finish,Lite.Chart.size,α.pad.counted,Panel.size]
        omega
      simp only [finish];scalar_charges


end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire
