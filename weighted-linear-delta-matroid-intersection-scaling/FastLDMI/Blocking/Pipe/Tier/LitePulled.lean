import FastLDMI.Blocking.Pipe.Tier.LitePulling

/-! The replay traverses only successful events and one final poll per stage. The extra full marks are retained in the valuation. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Flow
open Finset LDMI Micro Arms.Dag Spool
open MM (Result)
open Control
noncomputable section

variable {I K D P Q R J : Type} [Fintype I] [LinearOrder I] [Field K] [DecidableEq K]
   {L₀ W₀ W cap n m t u : ℕ} {p : Driver I P Q R} {s : R} {g : P → R}
   {cache cache' : Finset I} {xs us : List P} {ys zs : List Q}
   {win hard : Bool} {bill : Spool.Bill I} {e₀ : Pulse I Q} {recpt : Receipt I K D Q}
   {r : R} {v₀ : Q} {d₀ : P}
   {a b c₀ cost fuel n₀ : ℕ} {v : Tower I Q J} {τ : Tower I P R}

variable {events : List (StageEvent I P Q R)} {endAt : Option R} {log : Sheet τ}

theorem line_allow (c : Controller L₀ W₀ p)
    (h : Log p s xs ys win bill events endAt) (w : W₀ ≤ W) :
    linePrice c (events,endAt) ≤ (units L₀ bill+1)*(120000*W+100) := by
  refine le_trans ?_ (Nat.mul_le_mul_left (units L₀ bill+1)
    (show 120000*W₀+100 ≤ 120000*W+100 by omega))
  induction h with
  | wait a =>
    have k := c.poll_cost a
    have : finalWait ≤ 100 := by decide
    simp only [linePrice,List.map_nil,List.sum_nil,closePrice,units,Bill.empty,
      zero_add,mul_zero,one_mul]
    omega
  | @receive s f x xs ys win bill es t a l ih =>
    have k := input_rate c a x
    have y : units (I:=I) L₀ Bill.tick = 1 := by simp [units,Bill.tick]
    simp only [linePrice,List.map_cons,List.sum_cons,Flow.add,y,Nat.add_mul,one_mul] at ih ⊢
    omega
  | send a l ih =>
    have k := send_rate c a
    simp only [linePrice,List.map_cons,List.sum_cons,Flow.add,Nat.add_mul,one_mul] at ih ⊢
    omega
  | hit a g =>
    have k := send_rate c a
    simp only [linePrice,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      closePrice,Nat.add_mul,one_mul]
    omega

def scriptPrice : {P R : Type} → {τ : Tower I P R} → Script I K D L₀ W τ → Sheet τ → ℕ
  | _,_,_,.finish,_ => offload
  | _,_,_,.layer _ _ code d,l => prepareStage + linePrice code l.1 + scriptPrice d l.2

def scriptAllowance (W depth u : ℕ) :=
  offload + depth * prepareStage + (u + depth)*(120000*W+100)

theorem script_allow (d : Script I K D L₀ W τ) (h : Scalar.Causal τ s xs win bill log) :
    scriptPrice d log ≤ scriptAllowance W τ.depth (units L₀ bill) := by
  induction d generalizing win bill with
  | finish =>
    rw [scriptPrice]
    unfold scriptAllowance;omega
  | @layer _ _ _ _ p v w b receipt code child ih =>
    rw [Scalar.Causal] at h
    obtain ⟨_,_,_,e,g,rfl⟩ := h
    have m := line_allow code e b
    have n := ih g
    rw [scriptPrice]
    simp only [scriptAllowance,Tower.depth,Flow.add,Nat.add_mul,one_mul,Prod.eta] at n m ⊢
    omega

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Flow

