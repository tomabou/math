import NR15.Tier.RsFunds
import NR15.Tier.RwShip
import NR15.Tier.XsPaired
import NR53.InitLabPeriodDualKit
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle.Veil
open Matrix Finset Skew Skew.Hubs Front Wedge Phys Classical
open NR53.Branched.Rescan.Period NR53.Branched.Rescan.Period.Bound
namespace Shadow
variable {F : Type} [Field F] [DecidableEq F] {n p j l t r T : ℕ}
  {I : Type*} {B : I → ℝ}


abbrev PairState (F : Type) := Atlas F × Cabinet F
abbrev TwinReturn (F : Type) := PairState F × ℕ × Mem Segment
def begin (r : Return F) := (state r.1,r.2)

theorem finish (r : I → Return F) :
    Paid F (begin ∘ r) (fun i => state (retrace (r i).2.1 (r i).2.2 (6*(r i).2.1) (r i).1))
      (fun i => cost (r i).2.1 (r i).1) := by
  let p := fun i => (r i).2.1
  let R := fun i => 6*p i
  let B := fun i => (r i).2.2
  let y := fun i => (r i).1
  let s := fun i => rise (p i) (B i) (R i) (y i)
  let U := fun i k => charge (p i) (y i) (R i - 1 - k)
  have v : ∀ i k, k < R i → 1 ≤ U i k := fun _ _ _ => charge_pos _ _ _
  have h : Budget (fun i => cost (p i) (y i)) := fun _ => cost_pos _ _
  have q : Fixed F (fun x : TwinReturn F => 6*x.2.1) := by circuit
  refine (Paid.amortized (s:=fun i k => state (s i k)) (n:=R) h v 1 ?_ (q.paid (begin ∘ r) h) Paid.input.fst ?_).congr
    (fun i => congrArg state (rise_result _ _ _ _))
  · intro i
    unfold U
    rw [sum_range_reflect,Nat.cast_one,one_mul]
    exact le_add_of_nonneg_left zero_le_one
  let args := fun j : Tick R => ((begin (r j.1),j.2.val),state (s j.1 j.2.val))
  let W := fun j : Tick R => U j.1 j.2.val
  have hW : Budget W := fun j => v _ _ j.2.isLt
  have o : Fixed F (fun x : (TwinReturn F × ℕ) × PairState F =>
      (x.1.1.2.1, 6*x.1.1.2.1-1-x.1.2)) := by circuit
  have z := o.paid args hW
  have l := z.seq (span_paid _ (fun j => charge_ge _ _ _))
  have g := Paid.input (a:=args) (F:=F) (T:=W)
  have k := ((g.fst.fst.snd.snd.pair z.snd).thenFixed
    (show Fixed F (fun x : Mem Segment × ℕ => x.1 x.2) by circuit) hW)
  have w := g.snd.pair (z.snd.pair (l.pair k))
  refine w.seq ((up (fun j : Tick R => (s j.1 j.2.val,R j.1-1-j.2.val,span (p j.1) (R j.1-1-j.2.val),B j.1 (R j.1-1-j.2.val)))).mono ?_)
  intro j
  change upCost (s j.1 j.2.val) (span (p j.1) (R j.1 - 1 - j.2.val)) ≤
    charge (p j.1) (y j.1) (R j.1 - 1 - j.2.val)
  unfold s charge upCost
  rw [rise_rate]
  exact le_add_of_nonneg_left (by positivity)


end Shadow
end NR53.Repair.Actual.Middle.Veil

