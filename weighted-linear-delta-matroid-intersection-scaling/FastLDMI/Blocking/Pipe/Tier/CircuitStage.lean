import FastLDMI.Blocking.Pipe.Tier.CircuitNote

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


structure Stage (q : Room d) (I K : Type) [LinearOrder I] where
  table : Table q I K
  slots : List ℕ

def Stage.view (s : Stage q I K) : Panel I := ⟨s.table.pad,s.slots⟩

structure Live (s : Stage q I K) (A : I → I → K) (S L H : Finset I) (φ : I → I)
    (v : RecordState I X K) : Prop where
  ok : s.view.Ok A S L φ
  stores : Stores (s.view.frame S L φ (H \ S)) s.table v.1
  palette : Palette A S H v.2
  admits : (s.view.frame S L φ (H \ S)).Admits v.2

def stage (A : I → I → K) (H : Finset I) (ord : I → X) (x : Turn I X K)
    (s : Stage q I K) : Result (Stage q I K × Ack I K) :=
  let u := x.run A H ord s.table
  ⟨(⟨u.value.1,more s.slots u.value.2⟩,u.value.2),
    fields 2 + callWith 5 + u.cost + fields 2 + readNode 1 + push1 +
    formNode 2 + produce 2⟩

structure Step (A : I → I → K) (S L H : Finset I) (φ : I → I) (st : Stage q I K)
    (y : RecordState I X K × Reply I K)
    (z : Result (Stage q I K × Ack I K)) (n : ℕ) : Prop where
  live : Live z.value.1 A S L H φ y.1
  move : st.view.Moves z.value.1.view
  display : Display z.value.1.view A S L φ (H \ S) z.value.2 y.2
  growth : z.value.1.view.size ≤ st.view.size + n
  time : z.cost + z.value.1.table.names.credit ≤ n*rate q + st.table.names.credit

variable {st : Stage q I K} {val : RecordState I X K}

theorem Live.after {z : Result (Table q I K × Ack I K)} {y : RecordState I X K × Reply I K}
    (h : Live st A S L H φ val) (a : Guide A S L) (b : Prefix A S L H)
    (k : Run (st.view.frame S L φ (H \ S)) st.table y.1.1 (isAck y.2 (st.view.frame S L φ (H \ S))) z n)
    (m : ∀ U, y.2 = .loss U → ∃ t, Dye A S H U t)
    (u : y.1.2 = val.2 ∨ ∃ U, y.2 = .loss U ∧ y.1.2 = over (H \ S) val.2 U) :
    let s' : Stage q I K := ⟨z.value.1,more st.slots z.value.2⟩
    Live s' A S L H φ y.1 ∧ st.view.Moves s'.view ∧
      Display s'.view A S L φ (H \ S) z.value.2 y.2 := by
  obtain ⟨g,v⟩ := h.ok.grow k.ext
  have e := Echo.later k.post (g.frame (U:=H \ S) Subset.rfl)
  have w (U) (l : y.2 = .loss U) : ∃ t, Dye A S L U t := by
    obtain ⟨x,t⟩ := m U l
    exact ⟨_,b.rise t⟩
  obtain ⟨g',v',e'⟩ := v.note e w
  have r := g.trans g'
  obtain ⟨f₁,f₂⟩ := advance (b.shrink a) h.palette h.admits r e' m u
  exact ⟨⟨v',k.store.later (r.frame Subset.rfl),f₁,f₂⟩,r,e'⟩


end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire
