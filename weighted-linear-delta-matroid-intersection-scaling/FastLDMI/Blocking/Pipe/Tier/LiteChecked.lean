import FastLDMI.Blocking.Pipe.Tier.LiteTour

/-! The charged implementation of each checkpoint preserves the semantic burst and the list of first column requests. -/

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

variable {v₁ v₂ y₀ : J} {z₀ : R × J} {bill₁ bill₂ : Spool.Bill I}
    {parent : Script I K D L₀ W τ} {child : Script I K D L₀ W v}
    {bound : W₀ ≤ W}

theorem absorb_result (code : Controller L₀ W₀ p) (rc : Receipt I K D Q)
    (g : W₀ ≤ W)
    (h : Burst p L₀ cap cache s xs r us ys hard bill)
    (d : Tallied W L₀ (bill.stock cache) v₁ win bill₁ m
      (tour L₀ cap fuel child y₀ ys (bill.stock cache)))
    (endNow : (win || !hard) = true) :
    Tallied W L₀ cache (r,v₁) win (bill.join bill₁) (m+1)
      (tour L₀ cap (fuel+1) (.layer g rc code child) (s,y₀) xs cache) := by
  obtain ⟨q,e,f,t⟩ := pump_spec code rc h
  obtain ⟨l,y,u,b⟩ := d
  refine ⟨.send q l .done,?_,?_⟩
  · simpa using deliverJoin e y (deliverEmpty L₀ ((bill.join bill₁).stock cache))
  rw [tour]
  simp only [f,u,endNow,if_true,absorb,Bill.stock_join]
  exact ⟨trivial,absorb_time g t b⟩

theorem resume_result (code : Controller L₀ W₀ p) (rc : Receipt I K D Q)
    (g : W₀ ≤ W)
    (h : Burst p L₀ cap cache s xs r us ys true bill)
    (d : Tallied W L₀ (bill.stock cache) v₁ false bill₁ m
      (tour L₀ cap fuel child y₀ ys (bill.stock cache)))
    (a : Tallied W L₀ ((bill.join bill₁).stock cache) z₀ win bill₂ n
      (tour L₀ cap fuel (.layer g rc code child) (r,v₁) us ((bill.join bill₁).stock cache))) :
    Tallied W L₀ cache z₀ win ((bill.join bill₁).join bill₂) (m+1+n)
      (tour L₀ cap (fuel+1) (.layer g rc code child) (s,y₀) xs cache) := by
  obtain ⟨q,e,f,t⟩ := pump_spec code rc h
  obtain ⟨l,y,u,b⟩ := d
  obtain ⟨l',y',u',b'⟩ := a
  refine ⟨.send q l l',deliverJoin e y y',?_⟩
  rw [tour]
  rw [Bill.stock_join] at u' b'
  simp only [f,u,Bool.not_true,Bool.or_self,Bool.false_eq_true,if_false,rerun,
    Bill.stock_join,u']
  exact ⟨trivial,again_time g t b b'⟩


theorem checked_finish (W L₀ cap : ℕ) :
    Checked L₀ cap (Script.finish (I:=I) (K:=K) (D:=D) (W:=W)) := by
  intro s xs C t win a n fuel h b
  cases h <;> refine ⟨.done,deliverEmpty L₀ C,?_⟩ <;>
    rw [tour] <;>
    simp only [atEnd,List.isEmpty_nil,List.isEmpty_cons,Bool.not_true,Bool.not_false,
      Bill.stock,union_empty,allowance,units,Bill.empty,Nat.zero_add,Nat.mul_zero,one_mul] <;>
    constructor <;> first | trivial | change 8 ≤ rate W;unfold rate;omega

theorem checked_layer (g : W₀ ≤ W) (rc : Receipt I K D Q)
    (code : Controller L₀ W₀ p) (d : Checked L₀ cap child) :
    Checked L₀ cap (.layer g rc code child) := by
  intro s xs C t win a n fuel h b
  change Push _ _ _ _ _ _ _ _ _ _ _ at h
  induction h generalizing fuel with
  | win first low =>
    cases fuel with
    | zero => omega
    | succ u => exact absorb_result code rc g first (d low (by omega : _ ≤ u)) rfl
  | idle first low =>
    cases fuel with
    | zero => omega
    | succ u => exact absorb_result code rc g first (d low (by omega : _ ≤ u)) rfl
  | again first low _ ih =>
    cases fuel with
    | zero => omega
    | succ u =>
      exact resume_result code rc g first (d low (by omega : _ ≤ u)) (ih (by omega))

theorem Script.checked (c : Script I K D L₀ W τ) (cap : ℕ) : Checked L₀ cap c := by
  induction c with
  | finish => exact checked_finish W L₀ cap
  | layer g rc code _ ih => exact checked_layer g rc code ih

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Flow

