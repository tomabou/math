import FastLDMI.Blocking.Pipe.Scalar.LayerRun

/-! Bottom-up execution using the same masks and frozen tables as the forward script. -/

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

variable (w : Zone I X K)

local notation "Ta" => ActiveTape X I K
local notation "Cu" => Cursor I X K
local notation "Tb" => TaskB I X K
local notation "Fa" => Face I X K
local notation "Pt" => Packet I X K
local notation "Ln" => Lane I K
local notation "Mt" => Mail X I K
local notation "Cl" => X → Option I
local notation "Pl" => List (Option I)

local notation "Bk" => CacheBook I X K
local notation "Si" => Sides I
local notation "Fd" => ForkData I X K
local notation "Rp" => Reply I K
local notation "Pn" => Plan I K
local notation "Pk" => PacketLog I X K
local notation "St" => Stroke I X K
local notation "Pair" => Bk × Option Pn
local notation "Pick" => Bk × Rp
open Control
variable {v m₀ : Bk} {r : Rp} {z : Pair} {j : Pick} {d₀ : PathLog I X K}
    {fl : FlatLog I X K} {job : DuelLog I X K} {p₀ : Pk} {s : Si} {g₀ : Fd}
variable {D : Type} {hs : List (Finset I)} {rs ys : List (Reply I K)}
local notation "Res" => Resolution D I K
local notation "Bids" => List (Bid D I K)
local notation "Doss" => Dossier I X K
local notation "Data" => List (BidEvent I X K D) × Doss
local notation "Layer" => Digest I X K

def startLower (t : MM.Result (List Rp)) :=
  MM.Result.mk t.value (2*test1+fields 3+callWith 2+t.cost+produce 1)

def liftLower (t u : MM.Result (List Rp)) :=
  MM.Result.mk u.value (2*test1+fields 7+callWith 4+t.cost+callWith 3+u.cost+produce 1)

inductive LayersRun (w : Zone I X K) : Finset I → List (Finset I) →
    Doss → MM.Result (List Rp) → Prop
  | bottom {L es} : LayersRun w L [] ⟨[],es⟩ (startLower (sourceLoop w es))
  | more {L H hs d a t u} :
      LayersRun w (L \ H) hs d t → LayerRun ((w.atLive L).slab H) a t.value u →
      LayersRun w L (H::hs) (d.add a) (liftLower t u)

namespace LayersRun
variable {w} {doc : Dossier I X K} {u z : MM.Result (List (Reply I K))}

theorem unique (h : LayersRun w L hs doc u) (g : LayersRun w L hs doc z) : u = z := by
  generalize e : doc = d' at g
  induction h generalizing z d' with
  | bottom => cases g;cases e;rfl
  | @more L H hs d a t u h k ih =>
    cases g with
    | @more _ _ _ d' a' t' u' v b =>
      have n : a = a' ∧ d = d' := by
        cases d;cases d'
        simp [Dossier.add] at e ⊢
        tauto
      obtain ⟨rfl,rfl⟩ := n
      obtain rfl := ih d rfl v
      rw [k.unique b]

theorem completes (l : Unrolled w L hs doc rs) : ∃ t, LayersRun w L hs doc t ∧ t.value = rs := by
  induction l with
  | bottom => exact ⟨_,.bottom,sourceLoop_value ..⟩
  | more _ h ih =>
    obtain ⟨t,g,rfl⟩ := ih
    obtain ⟨u,k,rfl⟩ := LayerRun.completes h
    exact ⟨_,.more g k,rfl⟩

theorem cost (h : LayersRun w L hs doc u) :
    u.cost ≤ doc.weight*(12000*w.size)+hs.length*130+25 := by
  induction h with
  | @bottom _ es =>
    have k := sourceLoop_cost w es
    have s := Nat.mul_le_mul_left es.length
      (show 2100*w.size ≤ 12000*w.size by omega)
    simp only [Dossier.weight,List.map_nil,List.sum_nil,add_zero,startLower,
      List.length_nil];scalar_charges
  | @more L H hs d a t u h k ih =>
    have s := k.cost
    change u.cost ≤ (a.1.length+a.2.length)*(12000*w.size)+75 at s
    have b : (d.add a).weight = d.weight+(a.1.length+a.2.length) := by
      simp only [Dossier.add,Dossier.weight,List.map_cons,List.sum_cons]
      omega
    rw [b,Nat.add_mul]
    simp only [liftLower,List.length_cons];scalar_charges

end LayersRun

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
