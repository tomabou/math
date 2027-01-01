import FastLDMI.Blocking.Pipe.Scalar.PathActions

/-! The charged actions update the same logical masks as the DFS grammar. -/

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
theorem pathReply_value (v : Bk) (a : X) (r : Rp) :
    viewPath w (pathReply w v a r).value =
      (commit (CacheBook.read w v) a r, planOf r) := by
  cases r <;> simp [pathReply,viewPath,commit,planOf,record]

theorem pathResume_value (v : Bk) (a b : X) :
    CacheBook.read w (pathResume w v a b).value =
      (CacheBook.read w v).link a b ((CacheBook.read w v).hold b) := by
  rw [pathResume,Program.value,CacheBook.read_connect]
  rfl

theorem pathRise_value (i : I) (z : Pair) :
    viewPath w (pathRise w i z).value = PathLog.rise w.live w.plan.ord i (viewPath w z) := by
  rcases z with ⟨_,_|_⟩ <;> rfl

theorem pathJoin_value (a b e : X) (z : Pair) :
    viewPath w (pathJoin w a b e z).value = PathLog.attach a b e (viewPath w z) := by
  rcases z with ⟨_,_|_⟩
  · simp only [viewPath,pathJoin,Program.value,CacheBook.read_connect,PathLog.attach];rfl
  rfl

theorem pathWrap_value (a : X) (z : Pair) :
    viewPath w (pathWrap w a z).value =
      ((viewPath w z).1,wrap (viewPath w z).1 w.live a ((viewPath w z).1.val a) (viewPath w z).2) := by
  rcases z with ⟨_,_|_⟩ <;> rfl

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
