import FastLDMI.Blocking.Pipe.Tier.LiteLocalCost

/-! Exact data requests and charges through a speculative checkpoint, with whole-row charges additive across a burst. -/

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

theorem pump_spec (k : Controller L₀ W₀ p) (rc : Receipt I K D Q)
    (h : Burst p L₀ cap cache s xs r us ys hard bill) :
    ∃ q, Stored cache bill q ∧
      (pump L₀ k rc cap cache s xs).value = ⟨bill.stock cache,r,us,ys,hard,q⟩ ∧
      (pump L₀ k rc cap cache s xs).cost ≤ (units L₀ bill+1)*pumpUnit W₀ := by
  induction h with
  | stop =>
    refine ⟨.empty,.empty _,?_⟩
    rw [pump.eq_def]
    simp only [units,Bill.stock,union_empty,Bill.empty,mul_zero,Nat.zero_add,one_mul,Delivery.stop]
    exact ⟨trivial,stop_limit W₀⟩
  | @idle C s f n e =>
    refine ⟨.empty,.empty _,?_⟩
    rw [pump_empty e]
    simp only [units,Bill.stock,union_empty,Bill.empty,mul_zero,Nat.zero_add,one_mul,Delivery.stop]
    exact ⟨trivial,wait_limit k e⟩
  | @take C s f x xs t us ys n hard a e _ ih =>
    obtain ⟨q,b,v,g⟩ := ih
    refine ⟨q,b.take,?_⟩
    rw [pump_take e]
    simp only [v,Bill.stock_join]
    constructor
    · simp [Bill.stock,Bill.tick]
    have y := Nat.add_le_add (take_limit k e x) g
    rw [add,add_assoc (units L₀ _),Nat.add_mul]
    have ht : units L₀ (Bill.tick (I:=I)) = 1 := by simp [units,Bill.tick]
    rw [ht,one_mul]
    simpa only [add_assoc] using y
  | @give C s t e xs u us ys n hard a d _ ih =>
    obtain ⟨q,b,v,g⟩ := ih
    refine ⟨q.insert rc C e,b.add,?_⟩
    rw [pump_give d]
    simp only [v,Bill.stock_join,Delivery.post,optPush_eq]
    refine ⟨trivial,?_⟩
    rw [add,add_assoc (units L₀ _),Nat.add_mul]
    exact Nat.add_le_add (give_limit k rc C d) g

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Flow

