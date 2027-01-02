import NR15.Tier.XrTurn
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


def state (x : Atlas F) := (x,Uncut.thin x.1)

theorem tick (a : I → Atlas F) :
    Paid F (state ∘ a) (fun i => state (action (a i))) (fun i => visitTime (a i).1.1) := by
  have b := Paid.input (F:=F) (a:=state ∘ a) (T:=fun i => visitTime (a i).1.1)
  refine (b.fst.seq (paid_action _)).pair ?_
  have t := (b.fst.fst.pair b.snd).seq (paid_dual_tick (fun i => (a i).1))
  refine t.snd.congr ?_
  intro i
  unfold action
  rw [Front.tick,leftTime]
  split <;> rfl

theorem run (a : I → Atlas F) :
    Paid F (state ∘ a) (fun i => state (sweep (a i))) (fun i => estimate (a i)) := by
  have u : Budget (fun i => visitTime (a i).1.1) := fun i =>
    (aspect_bound _).trans (smaller _)
  have h : Budget (fun i => estimate (a i)) := fun i => estimate_pos _
  have c : Paid F (state ∘ a) (fun i => leftTime (a i).1) (fun i => estimate (a i)) :=
    Paid.input.fst.fst.fst.fst.snd.snd.fst
  refine paired_loop a (fun i => leftTime (a i).1) action state
    (fun x => visitTime x.1.1) u h c ?_ same_rate tick
  intro i
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (zero_le_one.trans (u i))

def combine (x : Atlas F) (z : Cabinet F) : Cabinet F := (Uncut.thinPacket x.1.1,z.2)

def entry (r : EntryFrame F) := (state r.1,r.2)

theorem up (r : I → EntryFrame F) :
    Paid F (entry ∘ r) (fun i => state (climbUp (r i).1 (r i).2.1 (r i).2.2.1 (r i).2.2.2))
      (fun i => upCost (r i).1 (r i).2.2.1) := by
  let T := fun i => upCost (r i).1 (r i).2.2.1
  let y : I → Atlas F := fun i =>
    (turn (r i).1.1 (r i).1.2 (r i).2.1 (r i).2.2.1 (r i).2.2.2,(r i).1.2)
  have b : Budget T := fun i => up_pos _ _
  have v := Paid.input (F:=F) (a:=entry ∘ r) (T:=T)
  have t := (v.fst.fst.pair v.snd).seq ((paid_turn r).mono (U:=T) (fun i => visit_le_up _ _))
  have m : Fixed F (fun z : Atlas F => Uncut.thinPacket z.1.1) := by circuit
  have t₁ : Paid F (entry ∘ r) (state ∘ y) T := t.pair ((t.thenFixed m b).pair v.fst.snd.snd)
  have p := t₁.seq (run y)
  have z := (p.fst.pair v.snd.snd).seq ((paid_unturn _).mono (fun i =>
    (same_rate (y i) (r i).2.2.1).le.trans (visit_le_up (r i).1 _)))
  exact z.pair ((z.thenFixed m b).pair p.snd.snd)

end Shadow
end NR53.Repair.Actual.Middle.Veil

