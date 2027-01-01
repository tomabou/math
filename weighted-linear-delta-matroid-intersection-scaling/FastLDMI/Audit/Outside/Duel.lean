import FastLDMI.Audit.Outside.Flat
import FastLDMI.Audit.Outside.Tag

/-!
# A duel as a deterministic descent over input cursors

The only fork test is the tag of the first child's computed reply.
All unwind operations use that reply and the actual updated cache.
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

def sendProxy (w : Zone I X K) (ψ : I → I) (a b u v i j : X) (s : Si) (p : Result (Pair)) :
    Result (Pick) :=
  let t := relay w u v i j p
  let y := prompt w b t.value
  let r := sealMachine w ψ a b s y.value
  ⟨r.value,startProxy+t.cost+callWith 2+y.cost+callWith 5+r.cost+produce 2⟩

def sendFlat (w : Zone I X K) (ψ : I → I) (a b : X) (s : Si) (q : Option (X × (I → K)))
    (v : Result Bk) (p : Result (Pair)) : Result (Pick) :=
  let y := closeFlat w b s q p.value
  let k := callWith 2+v.cost+callWith 2+p.cost+callWith 4+y.cost+produce 2
  let r := sealMachine w ψ a b s y.value
  ⟨r.value,beginDuel+tokenRead 1+callWith 5+k+callWith 5+r.cost+produce 2⟩

def early (w : Zone I X K) (ψ : I → I) (a b : X) (s : Si) (f : Fd)
    (q : Result Bk) (v : Result Si) (t : Result (Pick)) : Result (Pick) :=
  let y := liftMachine w ψ f t.value
  let r := sealMachine w ψ a b s y.value
  ⟨r.value,startFork+q.cost+v.cost+t.cost+hasWon+callWith 3+y.cost+callWith 5+r.cost+produce 2⟩

def right (w : Zone I X K) (ψ : I → I) (a b : X) (s : Si) (f : Fd)
    (q : Result Bk) (v : Result Si) (t u : Result (Pick)) : Result (Pick) :=
  let W := failureOf t.value
  let y := unwindMachine w f s W u.value
  let r := sealMachine w ψ a b s y.value
  ⟨r.value,startFork+q.cost+v.cost+t.cost+hasWon+turnRight+u.cost+
    callWith 4+y.cost+callWith 5+r.cost+produce 2⟩

inductive Duel (w : Zone I X K) (ψ : I → I) :
    List St → List Rp → Bk → Si → List St → List Rp → Result (Pick) → Prop
  | same {a b st rs m s} :
      Duel w ψ (.beginAt a b .same::st) rs m s st rs
        (let t := (materializeMask w).run (m,b)
         let r := sealMachine w ψ a b s (m,.loss t.value)
         ⟨r.value,beginDuel+callWith 2+t.cost+formNode 1+pair2+callWith 5+r.cost+produce 2⟩)
  | proxy {a b u v i j st rs m s s₁ r₁ p} :
      Path w st rs m s₁ r₁ p →
      Duel w ψ (.beginAt a b (.proxy u v i j)::st) rs m s s₁ r₁
        (sendProxy w ψ a b u v i j s p)
  | empty {a b st rs m s} :
      Duel w ψ (.beginAt a b .clear::.empty::st) rs m s st rs
        (let r := sealMachine w ψ a b s (m,.loss s.2)
         ⟨r.value,beginDuel+tokenRead 0+fetch1+formNode 1+pair2+callWith 5+r.cost+produce 2⟩)
  | flat {a b q st rs m s s₁ r₁ p} :
      Flat w st rs (storeFresh w m q).value s₁ r₁ p →
      Duel w ψ (.beginAt a b .clear::.wipe q::st) rs m s s₁ r₁
        (sendFlat w ψ a b s q (storeFresh w m q) p)
  | stop {a b f st rs m s s₁ r₁ t} :
      Duel w ψ st rs (borrow w m f).value (firstSides w ψ f s).value s₁ r₁ t →
      wins t.value.2 = true →
      Duel w ψ (.beginAt a b .clear::.split f::st) rs m s s₁ r₁
        (early w ψ a b s f (borrow w m f) (firstSides w ψ f s) t)
  | next {a b f st rs m s s₁ r₁ t s₂ r₂ u} :
      Duel w ψ st rs (borrow w m f).value (firstSides w ψ f s).value s₁ r₁ t →
      wins t.value.2 = false →
      Duel w ψ s₁ r₁ t.value.1 (f.second s (failureOf t.value)) s₂ r₂ u →
      Duel w ψ (.beginAt a b .clear::.split f::st) rs m s s₂ r₂
        (right w ψ a b s f (borrow w m f) (firstSides w ψ f s) t u)

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Tokens
