import FastLDMI.Audit.Outside.Packet
import FastLDMI.Audit.Epoch.ReadBack

/-!
# Metered layer decoding

There is one call of the stroke collector per layer. Both its strokes
and its cost pass to the same call of `Decode`. The actual instance
uses the table and local factors retained by the epoch branch.
-/
namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Tokens
open Finset LDMI Micro Arms.Dag Spool Control
open MM (Result)
noncomputable section
variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    [Fintype I] [Fintype X] {w : Zone I X K}

local notation "Bk" => CacheBook I X K
local notation "Si" => Sides I
local notation "Fd" => ForkData I X K
local notation "Rp" => Reply I K
local notation "Pn" => Plan I K
local notation "Pk" => PacketLog I X K
local notation "St" => Stroke I X K
local notation "Pair" => Bk × Option Pn
local notation "Pick" => Bk × Rp
variable {st st₀ st₁ st₂ : List (Stroke I X K)} {out₀ out₁ out₂ : List (Reply I K)}
    {d : PathLog I X K} {f : FlatLog I X K} {g : DuelLog I X K}
    {ψ : I → I} {v : CacheBook I X K} {s : Sides I}
open EpochAudit
variable {D : Type} {r : LocalData I K} {M : I → I → K} {d : Digest I X K}
    {x y : Result (List (Reply I K))} {a : Result (List (Stroke I X K))}
    {L : Finset I} {hs : List (Finset I)} {doc : Dossier I X K}

def Decode (w : Zone I X K) (d : Digest I X K) (a : Result (List St))
    (rs : List Rp) (u : Result (List Rp)) :=
  ∃ b, Scan w a.value rs (CacheBook.start w,w.plan.base) b ∧
    let c := restoreMissing d.1 b.value
    u = ⟨c.value,fields 2+callWith 2+a.cost+fields 2+callWith 3+b.cost+
       callWith 2+c.cost+produce 1⟩

theorem Decode.unique (h : Decode w d a out₀ x) (e : Decode w d a out₀ y) :
    x = y := by
  obtain ⟨_,b,rfl⟩ := h
  obtain ⟨_,c,rfl⟩ := e
  cases b.unique c
  rfl

theorem layer (h : LayerRun w d out₀ x) :
    Decode w d (Scalar.collectLoop w d.2) out₀ x := by
  obtain ⟨_,a,rfl⟩ := h
  exact ⟨_,parse w _ a,rfl⟩

theorem live (h : ReplayMarks.Layer r M w d out₀ x) :
    Decode w d (ReplayMarks.collectLoop r M w d.2) out₀ x := by
  obtain ⟨_,a,rfl⟩ := h
  exact ⟨_,parse w _ a,rfl⟩

inductive Layers (r : LocalData I K) (M : I → I → K) (w : Zone I X K) :
    Finset I → List (Finset I) → Dossier I X K → Result (List Rp) → Prop
  | bottom {L es} : Layers r M w L [] ⟨[],es⟩ (startLower (sourceLoop w es))
  | more {L H hs d a t u} :
      Layers r M w (L \ H) hs d t →
      Decode ((w.atLive L).slab H) a (ReplayMarks.collectLoop r M ((w.atLive L).slab H) a.2) t.value u →
      Layers r M w L (H::hs) (d.add a) (liftLower t u)

theorem Layers.unique (h : Layers r M w L hs doc x) (g : Layers r M w L hs doc y) : x = y := by
  generalize e : doc = d' at g
  induction h generalizing y d' with
  | bottom => cases g;cases e;rfl
  | @more L H hs d a t v h k ih =>
    cases g with
    | @more _ _ _ d' a' t' u' v b =>
      have n : a = a' ∧ d = d' := by
        cases d;cases d';simp [Dossier.add] at e ⊢;tauto
      obtain ⟨rfl,rfl⟩ := n
      obtain rfl := ih d rfl v
      rw [k.unique b]

theorem layers (h : ReplayMarks.Layers r M w L hs doc x) : Layers r M w L hs doc x := by
  induction h with
  | bottom => exact .bottom
  | more _ b ih => exact .more ih (live b)

def Read (r : LocalData I K) (M : I → I → K) (w : Zone I X K)
    (hs : List (Finset I)) (bs : List (Bid D I K))
    (data : List (BidEvent I X K D) × Dossier I X K) (a : Result (Resolution D I K)) :=
  ∃ t, Layers r M w w.live hs data.2 t ∧ a = finishRead w bs data t

variable {bs : List (Bid D I K)} {data : List (BidEvent I X K D) × Dossier I X K}
    {p q : Result (Resolution D I K)}

theorem Read.unique (h : Read r M w hs bs data p) (e : Read r M w hs bs data q) : p = q := by
  obtain ⟨_,a,rfl⟩ := h
  obtain ⟨_,b,rfl⟩ := e
  rw [a.unique b]

theorem read (h : ReplayMarks.ReadBack r M w hs bs data p) : Read r M w hs bs data p := by
  obtain ⟨_,a,rfl⟩ := h
  exact ⟨_,layers a,rfl⟩

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Tokens
