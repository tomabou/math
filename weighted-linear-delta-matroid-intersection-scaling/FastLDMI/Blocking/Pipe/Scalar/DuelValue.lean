import FastLDMI.Blocking.Pipe.Scalar.DuelMachine

/-! Projection of the charged lane interpreter to the semantic book and reply. -/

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
def lossMask (r : Rp) :=
  match r with
  | .loss W => W
  | .win _ => ∅

theorem failure_mask (j : Pick) : failureOf j = lossMask (viewPick w j).2 := by
  rcases j with ⟨_,_|_⟩ <;> rfl

theorem duelMachine_value (ψ : I → I) (d : DuelLog I X K) (v : Bk) (s : Si) :
    viewPick w (duelMachine w ψ d v s).value =
      d.eval w.matrix w.T w.live w.plan.ord ψ (CacheBook.read w v) s := by
  induction d generalizing v s with
  | same =>
    simp only [duelMachine,sealMachine_value,DuelLog.eval]
    rfl
  | proxy =>
    simp only [duelMachine,sealMachine_value,prompt_value,relayMachine_value,DuelLog.eval]
  | empty =>
    simp only [duelMachine,sealMachine_value,DuelLog.eval];rfl
  | flat =>
    simp only [duelMachine,sealMachine_value,frameFlat_value,DuelLog.eval]
  | early a b f d ih =>
    simp only [duelMachine,sealMachine_value,liftMachine_value,ih,borrow_value,
      firstSides_value,DuelLog.eval]
  | again a b f d n ih jh =>
    have k := ih (borrow w v f).value (firstSides w ψ f s).value
    have g := congrArg Prod.fst k
    change CacheBook.read w
      (duelMachine w ψ d (borrow w v f).value (firstSides w ψ f s).value).value.1 = _ at g
    simp only [duelMachine,sealMachine_value,unwindMachine_value,jh,failure_mask w,k,g]
    simp only [firstSides_value,borrow_value,DuelLog.eval,lossMask]
    all_goals rfl

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
