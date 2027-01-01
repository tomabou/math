import FastLDMI.Blocking.Pipe.Tier.LiteCheckpoint

/-! Finite checkpoint scheduler with a separate allowance for each resumption. -/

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

variable {code : Controller L₀ W₀ p}

def tour (L₀ cap : ℕ) : ℕ → {P R : Type} → {τ : Tower I P R} →
    Script I K D L₀ W τ → R → List P → Finset I → MM.Result (ArrivalLog I D R)
  | _,_,_,_,.finish,s,xs,C => atEnd s xs C
  | 0,_,_,_,.layer _ _ _ _,s,_,C => atLimit s C
  | fuel+1,_,_,_,.layer g label k child,s,xs,C =>
    let a := pump L₀ k label cap C s.1 xs
    let b := tour L₀ cap fuel child s.2 a.value.sent a.value.cache
    if b.value.answer || !a.value.hard then absorb a b
    else
      let c := tour L₀ cap fuel (.layer g label k child)
        (a.value.state,b.value.state) a.value.rest b.value.cache
      rerun a b c
termination_by structural fuel _ _ _ _ _ _ _ => fuel

def allowance (W L₀ : ℕ) (a : Spool.Bill I) (n : ℕ) := (units L₀ a+2*n+1)*rate W

theorem overhead (g : W₀ ≤ W) (a : Spool.Bill I)
    (t : cost ≤ (units L₀ a+1)*pumpUnit W₀) :
    70+cost ≤ (units L₀ a+1)*rate W := by
  have h : pumpUnit W₀ ≤ pumpUnit W := by unfold pumpUnit;omega
  have d := t.trans (Nat.mul_le_mul_left (units L₀ a+1) h)
  rw [rate,Nat.mul_add]
  omega

theorem absorb_time {b : Spool.Bill I} (g : W₀ ≤ W)
    (t : cost ≤ (units L₀ bill+1)*pumpUnit W₀) (z : u ≤ allowance W L₀ b m) :
    drain+cost+u+finishHere ≤ allowance W L₀ (bill.join b) (m+1) := by
  have v := Nat.add_le_add (overhead g bill t) z
  unfold allowance at v ⊢
  rw [←Nat.add_mul] at v
  refine le_trans (b:=70+cost+u) ?_ (v.trans (Nat.mul_le_mul_right _ ?_))
  · have : drain + finishHere ≤ 70 := by decide
    omega
  simp only [add];omega

theorem again_time {t' : ℕ} {b c : Spool.Bill I} (g : W₀ ≤ W)
    (t : cost ≤ (units L₀ bill+1)*pumpUnit W₀) (z : u ≤ allowance W L₀ b m)
    (r : t' ≤ allowance W L₀ c n) :
    drain+cost+u+resumeHere+t' ≤ allowance W L₀ ((bill.join b).join c) (m+1+n) := by
  have v := Nat.add_le_add (Nat.add_le_add (overhead g bill t) z) r
  unfold allowance at v ⊢
  rw [←Nat.add_mul,←Nat.add_mul] at v
  refine le_trans (b:=70+cost+u+t') ?_ (v.trans (Nat.mul_le_mul_right _ ?_))
  · have : drain + resumeHere ≤ 70 := by decide
    omega
  simp only [add];omega

def Tallied (W L₀ : ℕ) (C : Finset I) (t : R) (win : Bool) (bill : Spool.Bill I)
    (n : ℕ) (run : MM.Result (ArrivalLog I D R)) :=
  ∃ d, DeliveryLog L₀ C bill n d ∧ run.value = ⟨t,bill.stock C,win,d⟩ ∧
    run.cost ≤ allowance W L₀ bill n

def Checked (L₀ cap : ℕ) (script : Script I K D L₀ W τ) :=
  ∀ ⦃s xs C t win a n fuel⦄, Drive L₀ cap τ s xs C t win a n → n ≤ fuel →
    Tallied W L₀ C t win a n (tour L₀ cap fuel script s xs C)

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Flow

