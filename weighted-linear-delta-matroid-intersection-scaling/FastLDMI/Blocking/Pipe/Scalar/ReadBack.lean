import FastLDMI.Blocking.Pipe.Scalar.LayersRun

/-! Reconstruct a result from the replay columns and charge the script projections. -/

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

def finishRead (bs : Bids) (data : Data) (t : MM.Result (List Rp)) :=
  let u := resolveFinal w bs data.1 t.value
  MM.Result.mk u.value (fields 2+callWith 4+t.cost+callWith 4+u.cost+produce 1)

def ReadBack (hs : List (Finset I)) (bs : Bids) (data : Data) (r : MM.Result (Res)) :=
  ∃ t, LayersRun w w.live hs data.2 t ∧ r = finishRead w bs data t

namespace ReadBack
variable {w} {bs : List (Bid D I K)} {data : List (BidEvent I X K D) × Dossier I X K}
    {r z : MM.Result (Resolution D I K)} {answer : Resolution D I K}

theorem unique (h : ReadBack w hs bs data r) (g : ReadBack w hs bs data z) : r = z := by
  obtain ⟨_,h,rfl⟩ := h
  obtain ⟨_,g,rfl⟩ := g
  rw [h.unique g]

theorem completes (h : Reconstructed w hs bs data answer) :
    ∃ t, ReadBack w hs bs data t ∧ t.value = answer := by
  obtain ⟨_,u,rfl⟩ := h
  obtain ⟨t,k,rfl⟩ := LayersRun.completes u
  exact ⟨_,⟨t,k,rfl⟩,resolveFinal_value ..⟩

theorem cost (h : ReadBack w hs bs data r) :
    r.cost ≤ (data.1.length+data.2.weight)*(12000*w.size)+hs.length*130+150 := by
  obtain ⟨t,k,rfl⟩ := h
  have g := k.cost
  have z := resolveFinal_cost w bs data.1 t.value
  have m := Nat.mul_le_mul_left data.1.length (show 750*w.size ≤ 12000*w.size by omega)
  rw [Nat.add_mul]
  simp only [finishRead];scalar_charges

end ReadBack

def stripLineRun (μ : List X) : (L : Finset I) → (hs : List (Finset I)) →
    Sheet (line w μ L hs).stack → MM.Result (Doss)
  | _,[],s =>
    ⟨⟨[],s.1.1⟩,test1+fields 2+formNode 2+produce 1⟩
  | L,H::hs,s =>
    let a := stripLayer ((w.atLive L).slab H) μ (line w μ (L \ H) hs) s
    let t := stripLineRun μ (L \ H) hs a.2
    ⟨t.value.add a.1,test1+fields 2+fields (2+6+7)+formNode 2+callWith 4+t.cost+
      fields 2+push1+formNode 2+produce 1⟩

def stripRun (μ : List X) (hs : List (Finset I))
    (s : Sheet (conveyor w μ hs D).stack) :=
  let t := stripLineRun w μ w.live hs s.2.2
  MM.Result.mk (s.2.1.1,t.value) (fields 5+callWith 4+t.cost+formNode 2+produce 1)

theorem stripLineRun_spec (μ : List X) (L : Finset I) (hs : List (Finset I))
    (s : Sheet (line w μ L hs).stack) :
    (stripLineRun w μ L hs s).value = stripLine w μ L hs s ∧
    (stripLineRun w μ L hs s).cost ≤ hs.length*70+16 := by
  induction hs generalizing L with
  | nil => exact ⟨rfl,by simp only [stripLineRun];scalar_charges⟩
  | cons H hs ih =>
    have k := ih (L \ H) (stripLayer ((w.atLive L).slab H) μ (line w μ (L \ H) hs) s).2
    simp only [stripLineRun,stripLine,k.1,List.length_cons]
    exact ⟨trivial,by have := k.2;scalar_charges⟩

theorem stripRun_spec (μ : List X) (hs : List (Finset I))
    (s : Sheet (conveyor w μ hs D).stack) :
    (stripRun w μ hs s).value = stripScript w μ hs D s ∧
    (stripRun w μ hs s).cost ≤ hs.length*70+45 := by
  have k := stripLineRun_spec w μ w.live hs s.2.2
  simp only [stripRun,stripScript,k.1]
  exact ⟨trivial,by have := k.2;scalar_charges⟩

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
