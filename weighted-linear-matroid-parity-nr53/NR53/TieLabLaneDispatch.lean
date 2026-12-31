import NR53.TieLabLaneTick

/-! Execution and payment of both non-middle alternatives. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Outer
open Finset Snapshot Phase Substitute.Pool Packing
open NR53.Interval
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {x : Launch.Task F} {c : Fin x.1.pairs → ℤ}
  {u N M k : ℕ} {δ P R C : ℝ}
open Ordinary Recovery.Extract Renew
open Phys.Uncut
variable {B : Board F} {d : Reader F}
variable (y : Trip F) (v : I → Trip F) (e : Guard.Kit F δ) (z : Solver F δ)

theorem tick_budget : Budget (fun i => (v i).lump e z) :=
  fun i => (v i).enough_time e z

theorem pay_tick_special (g : ∀ i, (v i).branch = true) :
    Paced F (fun i => (v i).incoming) (fun i => display ((v i).tick e z))
      (fun i => (v i).lump e z) (fun i => (v i).delay z) := by
  have h := (pay_special v e).cap (fun i => (v i).min_delay z)
  refine (h.mono ?_).congr ?_
  · intro i
    rw [Trip.lump,dite_eq_left (g i)]
  intro i
  rw [Trip.tick,dite_eq_left (g i)]

theorem pay_tick_regular (g : ∀ i, (v i).branch ≠ true) (a : ∀ i, (v i).side) :
    Paced F (fun i => (v i).incoming) (fun i => display ((v i).tick e z))
      (fun i => (v i).lump e z) (fun i => (v i).delay z) := by
  have h := (pay_regular v e a).cap (fun i => (v i).min_delay z)
  refine (h.mono ?_).congr ?_
  · intro i
    rw [Trip.lump,dite_eq_right (g i),dite_eq_left (a i)]
  intro i
  rw [Trip.tick,dite_eq_right (g i),dite_eq_left (a i)]

/-! Apply the middle program on its exact, verified domain. -/
theorem pay_tick_middle (g : ∀ i, (v i).branch ≠ true) (a : ∀ i, ¬ (v i).side) :
    Paced F (fun i => (v i).incoming) (fun i => display ((v i).tick e z))
      (fun i => (v i).lump e z) (fun i => (v i).delay z) := by
  let f := fun i => (v i).call (g i) (a i)
  have h := (Paced.input (F:=F) (a:=fun i => (v i).incoming)
    (T:=fun i => z.bill (f i)) (Q:=fun i => (v i).delay z)).snd.seq (z.actual f)
  refine (h.mono ?_).congr ?_
  · intro i
    rw [Trip.lump,dite_eq_right (g i),dite_eq_right (a i)]
    exact le_add_of_nonneg_left (zero_le_one.trans Guard.one)
  intro i
  rw [Trip.tick,dite_eq_right (g i),dite_eq_right (a i)]

/-! Branch on the band of the remaining live set. -/
theorem pay_tick_common (g : ∀ i, (v i).branch ≠ true) :
    Paced F (fun i => (v i).incoming) (fun i => display ((v i).tick e z))
      (fun i => (v i).lump e z) (fun i => (v i).delay z) := by
  have t := ((pay_side v e).mono (fun i => (v i).min_time e z)).paced
    (fun i => (v i).delay z)
  apply Paced.split (tick_budget v e z) t
  · exact pay_tick_regular (fun i : {i // decide (v i).side = true} => v i.val) e z (fun i => g i.val)
      (fun i => of_decide_eq_true i.property)
  exact pay_tick_middle (fun i : {i // decide (v i).side ≠ true} => v i.val) e z (fun i => g i.val)
    (fun i w => i.property (decide_eq_true w))

end NR53.Branched.Rescan.Outer
