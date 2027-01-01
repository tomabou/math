import FastLDMI.Blocking.Pipe.Scalar.DuelValue

/-! The interpreter budget is linear in the actual token count, with a single workspace factor. -/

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
theorem duelMachine_cost (ψ : I → I) (d : DuelLog I X K) (v : Bk) (s : Si) :
    (duelMachine w ψ d v s).cost ≤ d.strokes.length*(7000*w.size) := by
  have p := w.positive
  induction d generalizing v s with
  | same a b =>
    let q := (materializeMask w).run (v,b)
    have h : q.cost ≤ 240 * w.size := (materializeMask w).run_time _
    have g := sealMachine_cost w ψ a b s (v,.loss q.value)
    dsimp only [q] at h g
    simp only [duelMachine,DuelLog.strokes,List.length_singleton,one_mul,beginDuel]
    scalar_charges
  | proxy a b u r i j d =>
    let y := relayMachine w u r i j d v
    have f := relayMachine_cost w u r i j d v
    have h := prompt_cost w b y.value
    have g := sealMachine_cost w ψ a b s (prompt w b y.value).value
    dsimp only [y] at h g
    have k := Nat.mul_le_mul_left d.strokes.length (show 2000*w.size ≤ 7000*w.size by omega)
    simp only [duelMachine,DuelLog.strokes,List.length_cons,Nat.add_mul,one_mul,startProxy,beginDuel]
    scalar_charges
  | empty a b =>
    have g := sealMachine_cost w ψ a b s (v,.loss s.2)
    simp only [duelMachine,DuelLog.strokes,List.length_cons,List.length_nil,beginDuel]
    scalar_charges
  | flat a b u d =>
    have f := frameFlat_cost w b s u d v
    have g := sealMachine_cost w ψ a b s (frameFlat w b s u d v).value
    have k := Nat.mul_le_mul_left d.strokes.length (show 2000*w.size ≤ 7000*w.size by omega)
    simp only [duelMachine,DuelLog.strokes,List.length_cons,Nat.add_mul,one_mul,beginDuel]
    scalar_charges
  | early a b f d ih =>
    have x := borrow_cost w v f
    have m := firstSides_cost w ψ f s
    specialize ih (borrow w v f).value (firstSides w ψ f s).value
    let t := duelMachine w ψ d (borrow w v f).value (firstSides w ψ f s).value
    have h := liftMachine_cost w ψ f t.value
    have g := sealMachine_cost w ψ a b s (liftMachine w ψ f t.value).value
    dsimp only [t] at h g
    simp only [duelMachine,DuelLog.strokes,List.length_cons,Nat.add_mul,one_mul,
      startFork,beginDuel,hasWon]
    scalar_charges
  | again a b f d n ih jh =>
    have x := borrow_cost w v f
    have m := firstSides_cost w ψ f s
    specialize ih (borrow w v f).value (firstSides w ψ f s).value
    let t := duelMachine w ψ d (borrow w v f).value (firstSides w ψ f s).value
    let W := failureOf t.value
    specialize jh t.value.1 (f.second s W)
    let y := duelMachine w ψ n t.value.1 (f.second s W)
    have h := unwindMachine_cost w f s W y.value
    have g := sealMachine_cost w ψ a b s (unwindMachine w f s W y.value).value
    dsimp only [t,W,y] at jh h g
    simp only [duelMachine,DuelLog.strokes,List.length_cons,List.length_append,Nat.add_mul,
      one_mul,startFork,beginDuel,hasWon,turnRight]
    scalar_charges

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
