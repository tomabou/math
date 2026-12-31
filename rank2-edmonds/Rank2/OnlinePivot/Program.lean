import Rank2.OnlinePivot.Schedule

/-! All dimensions use one executable family. The input-size gate is
an integer comparison. Invalid shapes simply return the starting
assignment. The mathematical radius occurs only in specification types. -/
set_option autoImplicit false
set_option exponentiation.threshold 10000
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
namespace Rank2.OnlinePivot.Given
open Online PivotLocal

variable {Q l z d n p m r : ℕ} {R : UniformMM.Config}

noncomputable def eligible (g : Given Q l R) (h : Stage.Size d n p m l) (B : ℕ) :
    Stage d n p m :=
  search (g.bank.start (Scale.big Q m)) (g.schedule h (r:=Scale.radius Q m) rfl B)

private instance : Decidable (Stage.Size d n p m l) := by
  unfold Stage.Size
  infer_instance

noncomputable def program (g : Given Q l R) (B : ℕ) : Plan :=
  fun d n p m => if h : Stage.Size d n p m l then g.eligible h B
    else .seq .snd (.seq .snd .snd)

def coefficient (Q z : ℕ) := z*((Q+4)^400+3)+4200

theorem step_le (Q z d n p m : ℕ) :
    stepPrice Q z d n p m+18+64 ≤ coefficient Q z*limit (d+n+p+m) := by
  have hu : 2 ≤ limit (d+n+p+m) := by unfold limit;omega
  unfold stepPrice coefficient
  rw [Nat.add_mul]
  omega

@[noinline,nospecialize] def atRadius (s : Guard (Given Q l R))
    (e : OnlineLocal.Executes s.spec.plan z) (h : Stage.Size d n p m l)
    (B : ℕ) (r : ℕ) (hr : r = Scale.radius Q m) :
    EC (s.spec.eligible h B) (stepPrice Q z d n p m+18) 610 := by
  have hq : Q ≤ r := hr.symm ▸ Scale.big Q m
  refine EC.adjust (searchEC (s.spec.bank.startEC hq) (scheduleEC s e h hr B) ?_) ?_
  · unfold stepPrice
    omega
  subst r
  rfl

def eligibleEC (s : Guard (Given Q l R)) (e : OnlineLocal.Executes s.spec.plan z)
    (h : Stage.Size d n p m l) (B : ℕ) :
    EC (s.spec.eligible h B) (coefficient Q z*limit (d+n+p+m)) 675 :=
  (EC.prepareEq (fun _ => measure Q m) (measure_ok Q m).1
    (measure_ok Q m).2.1 (measure_ok Q m).2.2 (atRadius s e h B)
    (search_price (s.spec.bank.startEC (Scale.big Q m)) _)).mono (step_le ..) le_rfl

def online (s : Guard (Given Q l R)) (e : OnlineLocal.Executes s.spec.plan z)
    (B : ℕ) : BoundedExec (s.spec.program B) (coefficient Q z) 676 :=
  fun _ _ _ _ => EC.branchD (fun h => eligibleEC s e h B)
    (fun _ => EC.snd.seq (EC.snd.seq EC.snd))

end Rank2.OnlinePivot.Given
