import NR15.Flag.MZDeck
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Macro.Migrate
open NR53 NR53.Front Finset NR53.Skew NR53.Skew.Hubs NR53.Phys
open NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested
open NR53.Branched NR53.Branched.Restart NR53.Branched.Refill NR53.Branched.Rescan.Period
open NR53.Packing NR53.Branched.Rescan.Period.Bound
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle NR53.Repair.Actual.Middle.Veil
open NR53.Repair.Actual.Middle.Veil.Release NR53.Repair.Actual.Middle.Veil.Prefixes
open NR15.Root NR15.Root.Mid NR15.Flag.Glass NR15.Flag.Lobby NR15.Run
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*}

theorem pay_backward (x : ι → Rig F) (N H : ι → ℕ)
    (b : ∀ i, Fits (x i) (N i) (H i)) :
    Paid F x (fun i => backward (x i)) (fun i => cost (N i) (H i)) :=
  Rig.pay_physical x N H b false

section
variable (x : ι → Rig F × Side F) (N H : ι → ℕ)
    (b : ∀ i, Fits (x i).1 (N i) (H i)) (r₀ : ∀ i, (x i).2.1 ≤ N i)
include b r₀
local notation "Λ" => fun i => cost (N i) (H i)

theorem pay_side :
    Paid F x (fun i => (x i).1.carry (x i).2) (Λ) := by
  have h : Budget (Λ) := fun i => Limit.pos (b i)
  let X := Rig F × Side F
  have y : Fixed F (fun x : X => x.1.width) := by circuit
  have l : Fixed F (fun x : X => x.1.direct) := by circuit
  have w : Fixed F (fun x : X => x.1.back) := by circuit
  have hi (i) : ((x i).1.width:ℝ) ≤ cost (N i) (H i) := Limit.width (b i)
  have hr (i) : ((x i).2.1:ℝ) ≤ cost (N i) (H i) :=
    (Nat.cast_le.mpr (r₀ i)).trans (Limit.high (b i))
  have u := y.payTab (.num 0) (show Fixed F (fun x : X × ℕ =>
    x.1.1.back (x.1.2.2.1.1 x.2)) by circuit) x h hi
  have v := pay_labels (r:=fun x : X => x.2.2.1.2.1) x h hi y l w (by circuit)
  have r := (show Fixed F (fun x : X => x.2.1) by circuit).payTab (.num 0)
    (show Fixed F (fun x : X × ℕ => x.1.1.back (x.1.2.2.1.2.2 x.2)) by circuit) x h hr
  have j := y.payTab (show Fixed F (fun _ : X => (0:F)) by circuit)
    (show Fixed F (fun x : X × ℕ => x.1.2.2.2.1 (x.1.1.direct x.2)) by circuit) x h hi
  have k := pay_labels (r:=fun x : X => x.2.2.2.2.1) x h hi y l w (by circuit)
  have m := pay_badge (m:=fun x : X => x.2.2.2.2.2) x h hi y l (by circuit)
  exact (u.pair (v.pair r)).pair (j.pair (k.pair m))

theorem pay_forward :
    Paid F x (fun i => forward (x i)) (fun i => cost (N i) (H i)) := by
  have g := Paid.input (F:=F) (a:=x) (T:=Λ)
  exact (g.fst.seq (Rig.pay_physical _ N H b true)).pair (pay_side x N H b r₀)

end
end NR15.Flag.Macro.Migrate
