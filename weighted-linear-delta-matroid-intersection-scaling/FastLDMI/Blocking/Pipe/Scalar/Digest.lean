import FastLDMI.Blocking.Pipe.Scalar.DossierSize

/-! One slab consumes the decision events and the lower replies. The output queue is restored in original request order. -/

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

variable {P₀ P₁ Q₀ Q₁ R₀ R₁ D : Type}
    {f₀ : P → P} {g₀ : Q → Q} {r₀ : R → J → Prop}
    {p : Driver I P Q R} {q : Driver I P Q J}
    {s : R} {y₀ : J} {xs us : List P} {ys zs : List Q}
    {win : Bool} {bill : Spool.Bill I}
    {a₀ a₁ : Assembly I P} {b₀ b₁ : Assembly I Q}

variable {μ : List X} {h₀ h₁ : Assembly I (Mail X I K)}
    {hs : List (Finset I)} {cap L₀ W : ℕ} {link : Memo.Link X I K}
    {v : Tower I Q J} {τ : Tower I P R}
    {F₀ F₁ : Finset I}

variable {cache cache' : Finset I} {r : R} {v₀ : Q} {d₀ : P}
    {e₀ : Pulse I Q} {code : Controller w p} {recpt : Receipt I K D Q}
    {hard : Bool} {a b c₀ cost fuel n₀ : ℕ}

variable {v₁ v₂ : J} {z₀ : R × J} {bill₁ bill₂ : Spool.Bill I}
    {parent : Script X K D W τ} {child : Script X K D W v}
    {bound : w.size ≤ W}

variable {fn : P → R} {west east : List Q}
variable {events more : List (StageEvent I P Q R)} {endAt final : Option R}
variable {raw msg msgs : List (Mail X I K)} {payload : List (Shipment I X K)}
    {stamp : ℕ → X} {bids : List (Bid D I K)}
def initialState (w : Zone I X K) : RecordState I X K :=
  (w.plan.baseTable w.T w.matrix,w.plan.base)

def readPackets (w : Zone I X K) (ps : List (PacketLog I X K)) :=
  runPackets w.matrix w.T w.live w.plan.ord ps (initialState w)

def LayerAnswer (w : Zone I X K) (d : Digest I X K)
    (rs ys : List (Reply I K)) :=
  ∃ ps, Reading (d.2.flatMap (paidMark w)) rs ps ∧
    ys = fill (d.1.filterMap present) (readPackets w ps).2

theorem LayerAnswer.unique {d : Digest I X K} {rs ys xs : List (Reply I K)}
    (h : LayerAnswer w d rs ys) (u : LayerAnswer w d rs xs) : ys = xs := by
  obtain ⟨_,a,rfl⟩ := h
  obtain ⟨_,b,rfl⟩ := u
  rw [a.unique b]

inductive Unrolled (w : Zone I X K) : Finset I → List (Finset I) →
    Dossier I X K → List (Reply I K) → Prop
  | bottom {L es} :
      Unrolled w L [] ⟨[],es⟩ (sourceQueue w.plan.row w.sources (es.filterMap inputOf))
  | more {L H hs d a rs ys} :
      Unrolled w (L \ H) hs d rs → LayerAnswer ((w.atLive L).slab H) a rs ys →
      Unrolled w L (H::hs) (d.add a) ys

theorem Unrolled.unique {d : Dossier I X K} {rs ys : List (Reply I K)}
    (h : Unrolled w L hs d rs) (g : Unrolled w L hs d ys) : rs = ys := by
  generalize e : d = d' at g
  induction h generalizing ys d' with
  | bottom => cases g;cases e;rfl
  | @more L H hs d a rs zs h t ih =>
    cases g with
    | @more _ _ _ d' a' rs' _ v b =>
      have n : a = a' ∧ d = d' := by
        cases d;cases d'
        simp [Dossier.add] at e ⊢
        tauto
      obtain ⟨rfl,rfl⟩ := n
      obtain rfl := ih d rfl v
      exact t.unique b

theorem strip_bottom (w : Zone I X K) {ms : List (Mail X I K)}
    (b : Test (Conveyor.sourceTest w.plan.row w.sources) ms win bill)
    (μ : List X) (L : Finset I) :
    ∃ s, Roll (line w μ L []) ms win s ∧
      Unrolled w L [] (stripLine w μ L [] s) (sourceQueue w.plan.row w.sources ms) := by
  cases b with
  | through y q =>
    obtain ⟨es,t,h⟩ := logExists y
    refine ⟨((es,t),()),mount_roll h (b₀:=⟨Unit,.endpt,()⟩) ⟨_,q⟩,?_⟩
    exact h.input ▸ Unrolled.bottom

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
