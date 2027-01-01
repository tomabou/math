import FastLDMI.Audit.Outside.DuelRead

/-!
# Strokes and replies to a cache update and a packet response

The two packet headers are distinguished by their paid fresh bit.
The caller never needs the grammatical tree witness to decide its next
step. It supplies the unconsumed suffix of each stream directly.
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

def skip (w : Zone I X K) (j : Packet I X K) (m : PhysicalState I X K) :
    Result (PhysicalAnswer I X K) :=
  let t := (readPacket w).run (m.1,j)
  let r := (materializeMask w).run (t.value,j.b)
  ⟨((t.value,m.2),.loss r.value),
    tokenRead 2+test1+callWith 2+t.cost+fetch1+callWith 2+r.cost+pair2+formNode 1+produce 2⟩

def play (w : Zone I X K) (ψ : I → I) (t : Result Bk) (r : Result (Pick)) :
    Result (PhysicalAnswer I X K) :=
  let y := recolorAnswer w ψ r.value
  ⟨y.value,tokenRead 2+test1+callWith 2+t.cost+fields 2+pair2+callWith 4+r.cost+
    callWith 2+y.cost+produce 2⟩

inductive ReadOne (w : Zone I X K) :
    List St → List Rp → PhysicalState I X K → List St → List Rp →
    Result (PhysicalAnswer I X K) → Prop
  | cached {j st rs m} :
      ReadOne w (.issue j false::st) rs m st rs (skip w j m)
  | fresh {j st rs} {m : PhysicalState I X K} {s₁ r₁ t} :
      Duel w m.2 st rs ((readPacket w).run (m.1,j)).value (∅,∅) s₁ r₁ t →
      ReadOne w (.issue j true::st) rs m s₁ r₁
        (play w m.2 ((readPacket w).run (m.1,j)) t)

variable {m : PhysicalState I X K} {p : PacketLog I X K}
    {x y : Result (PhysicalAnswer I X K)}

theorem packet (w : Zone I X K) (m : PhysicalState I X K)
    (h : p.valid) (st : List St) (rs : List Rp) :
    ReadOne w (p.strokes ++ st) (p.answers ++ rs) m st rs (packetMachine w p m) := by
  cases p with
  | skip => exact .cached
  | play j d => exact .fresh (parse_duel w m.2 _ _ (g:=d) h st rs)

theorem ReadOne.unique (h : ReadOne w st out₀ m st₁ out₁ x)
    (e : ReadOne w st out₀ m st₂ out₂ y) : st₁ = st₂ ∧ out₁ = out₂ ∧ x = y := by
  cases h with
  | cached => cases e;exact ⟨rfl,rfl,rfl⟩
  | fresh a =>
    cases e with
    | fresh b =>
      obtain ⟨rfl,rfl,rfl⟩ := a.unique b
      exact ⟨rfl,rfl,rfl⟩

theorem ReadOne.ne (h : ReadOne w st out₀ m st₁ out₁ x) : st ≠ [] := by
  cases h <;> simp

def save (x : Result (PhysicalAnswer I X K)) (u : Result (List Rp)) :=
  Result.mk (x.value.2::u.value) (test1+fields 2+callWith 2+x.cost+fields 2+
    callWith 2+u.cost+push1+produce 1)

/-- Stopping needs just a stroke-list tag test. No scan or even
emptiness test of the remaining replies is assumed. -/
inductive Scan (w : Zone I X K) :
    List St → List Rp → PhysicalState I X K → Result (List Rp) → Prop
  | done {rs m} : Scan w [] rs m ⟨[],test1+produce 1⟩
  | step {st rs m s₁ r₁ t x} :
      ReadOne w st rs m s₁ r₁ t → Scan w s₁ r₁ t.value.1 x →
      Scan w st rs m (save t x)

theorem Scan.unique {p q : Result (List Rp)} (h : Scan w st out₀ m p)
    (v : Scan w st out₀ m q) : p = q := by
  induction h generalizing q with
  | done =>
    cases v with
    | done => rfl
    | step b => exact (b.ne rfl).elim
  | step a _ ih =>
    cases v with
    | done => exact (a.ne rfl).elim
    | step b d =>
      obtain ⟨rfl,rfl,rfl⟩ := a.unique b
      rw [ih d]

theorem parse (w : Zone I X K) (m : PhysicalState I X K)
    {ps : List Pk} (h : Reading st out₀ ps) :
    Scan w st out₀ m (packetLoop w ps m) := by
  obtain ⟨a,rfl,rfl⟩ := h
  induction ps generalizing m with
  | nil => exact .done
  | cons p l ih =>
    obtain ⟨v,i⟩ := List.forall_mem_cons.mp a
    rw [List.flatMap_cons,List.flatMap_cons,packetLoop]
    exact .step (packet w m v _ _) (ih _ i)

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Tokens
