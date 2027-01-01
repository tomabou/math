import FastLDMI.Blocking.Pipe.Tier.LiteCircuit

/-! A replay strip retains traffic bits, strokes, and terminal answers. The correctness witness supplies local membership and verifies every mask used for recoloring. -/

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

variable [Fintype I] [Fintype X] {w : Zone I X K} {D : Type}

abbrev Slip (I X K : Type) := List Bool × List (Stroke I X K)

def Slip.cost (z : Slip I X K) := z.1.length + z.2.length

structure Compact (I X K : Type) where
  flags : List Bool
  layers : List (Slip I X K)
  bottom : List (Reply I K)

def Compact.volume (u : Compact I X K) :=
  u.flags.length + (u.layers.map Slip.cost).sum + u.bottom.length

def seedAnswer : Reply I K → Prop
  | .loss U => U = ∅
  | .win (.base ..) => True
  | _ => False

structure GoodLayer (w : Zone I X K) (live : Finset I) (z : Slip I X K)
    (ps : List (PacketLog I X K)) : Prop where
  earlier : Prefix w.matrix w.sources live w.live
  palette : Palette w.matrix w.sources w.live w.plan.base
  order : StrictAnti w.plan.ord
  split : ∀ f, Stroke.split f ∈ z.2 → f.k ∈ w.T
  masks : ∀ U, Pipe.Reply.loss U ∈ (readPackets w ps).2 →
    ∃ p, Dye w.matrix w.sources w.live U p

inductive Packed (w : Zone I X K) (bot : List (Reply I K)) :
    Finset I → List (Finset I) → List (Slip I X K) → List (Reply I K) → Prop
  | last {L} : (∀ r ∈ bot, seedAnswer r) → Packed w bot L [] [] bot
  | next {L H hs zs z rs ps} :
      Packed w bot (L \ H) hs zs rs →
      Reading z.2 rs ps →
      GoodLayer ((w.atLive L).slab H) w.live z ps →
      Packed w bot L (H::hs) (z::zs)
        (fill z.1 (readPackets ((w.atLive L).slab H) ps).2)

def Obtained (w : Zone I X K) (hs : List (Finset I)) (bs : List (Bid D I K))
    (u : Compact I X K) (v : Resolution D I K) :=
  ∃ rs, Packed w u.bottom w.live hs u.layers rs ∧
    applyReplies w.T w.plan.base bs (fill u.flags rs) = v

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

