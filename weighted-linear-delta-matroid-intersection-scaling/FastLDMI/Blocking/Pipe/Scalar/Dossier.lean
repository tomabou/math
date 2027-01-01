import FastLDMI.Blocking.Pipe.Scalar.Filters

/-! The downward replay ignores transient label shuttles. The selectors below are constant-length paths through the typed log spine. -/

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
abbrev FilterEvent (I X K : Type) :=
  StageEvent I (Mail X I K) (Packet I X K) (Option (Mail X I K))
abbrev SourceEvent (I X K : Type) :=
  StageEvent I (Mail X I K) Unit (Option (Mail X I K))
abbrev BidEvent (I X K D : Type) :=
  StageEvent I (Bid D I K) (Mail X I K) (ℕ × Option (Bid D I K))
abbrev Digest (I X K : Type) := List (FilterEvent I X K) × List (DeskEvent I X K)

structure Dossier (I X K : Type) where
  layers : List (Digest I X K)
  bottom : List (SourceEvent I X K)

def Dossier.weight (d : Dossier I X K) :=
  d.bottom.length + (d.layers.map (fun v => v.1.length + v.2.length)).sum

def Dossier.add (x : Digest I X K) (d : Dossier I X K) : Dossier I X K :=
  ⟨x::d.layers,d.bottom⟩

def stripLayer (w : Zone I X K) (μ : List X) (lower : Assembly I (Mail X I K))
    (s : Sheet (segment w μ lower).stack) : Digest I X K × Sheet lower.stack :=
  ((s.1.1,s.2.2.2.2.1.1),s.2.2.2.2.2.2.2)

def stripLine (w : Zone I X K) (μ : List X) : (L : Finset I) → (hs : List (Finset I)) →
    Sheet (line w μ L hs).stack → Dossier I X K
  | _,[],s => ⟨[],s.1.1⟩
  | L,H::hs,s =>
    let a := stripLayer ((w.atLive L).slab H) μ (line w μ (L \ H) hs) s
    (stripLine w μ (L \ H) hs a.2).add a.1

def stripScript (w : Zone I X K) (μ : List X) (hs : List (Finset I)) (D : Type)
    (s : Sheet (conveyor w μ hs D).stack) : List (BidEvent I X K D) × Dossier I X K :=
  (s.2.1.1,stripLine w μ w.live hs s.2.2)

def Sheet.weight : {P R : Type} → (τ : Tower I P R) → Sheet τ → ℕ
  | _,_,.endpt,_ => 0
  | _,_,.layer _ v,s => s.1.1.length + weight v s.2

theorem Causal.count {l : Sheet τ} (h : Causal τ s xs win bill l) :
    Sheet.weight τ l = bill.ticks := by
  induction τ generalizing win bill with
  | endpt =>
    change EndTrace _ _ _ _ at h
    cases h <;> rfl
  | layer p v ih =>
    rw [Causal] at h
    obtain ⟨_,_,_,r,g,rfl⟩ := h
    rw [Sheet.weight,r.count,ih g];rfl

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
