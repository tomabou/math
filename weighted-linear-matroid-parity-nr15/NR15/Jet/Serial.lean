import NR15.Jet.Receive
import NR15.Jet.Keys
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Jet

open NR53 NR53.Phys NR53.Front NR53.Branched NR53.Branched.Restart
open NR53.Substitute.Pool NR15.Flag NR15.Tier NR15.Tier.Market NR15.Cedar Finset
open NR15.Root.High NR15.Flag.Aux.Epoch
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {δ : ℝ}
  {t : Digit.Stage F} {s y : Digit.Frame F} {u : Ordinary.Answer}
  {b m n h k N M D G H Q g j c : ℕ} {o : Root.Output} {grid : Grid F}
open NR15.Pier NR15.Pier.Item NR15.Root.High.Glide
open NR53.Phys.Reader NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle
open NR53.Branched.Rescan.Renew NR53.Wedge NR53.Phase
open NR15.Bay NR53.Repair.Actual.Forest NR53.Phys.Uncut
variable {x : Attempt F c} {Y : Type} {a : I → Y} {T : I → ℝ} {E : I → ℕ}
  {X : I → Attempt F c} {A : ∀ i, Return δ k (X i)}

open NR53.Postorder.Split NR53.Branched.Refill NR53.Nested
open NR53.Postorder.Split.Pages NR53.Phys.Reader.Collect.Balance
open NR53.Contacts.Remap NR53.Contacts.Remap.Runs.Short
abbrev sliver (a : Return δ k x) : CropInput F := ((printed a).1.size,(profile a).1.1)

theorem bareOrder (a : Return δ k x) :
    (Heavy.run (footage (sliver a).1 (sliver a).2)).2.1 = keys a := by
  let D := (Middle.operand (wide₁ x) a.b.state a.table).2
  have e : footage (sliver a).1 (sliver a).2 = D.rankInput :=
    Prod.ext (Prod.ext rfl rfl) (Restitch.masks_next D)
  rw [e]

variable (A : ∀ i, Return δ k (X i))
theorem pay_serial :
    Paid F (fun i => (source (A i),keys (A i))) (fun i => serial (A i))
      (fun i => (fund (X i):ℝ)) := by
  let z := fun i => sliver (A i)
  have b : Budget (fun i => (fund (X i):ℝ)) := fun i => Nat.one_le_cast.mpr
    (show 1 ≤ fund (X i) by have := space (X i);omega)
  have p := Paid.input (F:=F) (a:= fun i => (source (A i),keys (A i))) (T:=fun i => (fund (X i):ℝ))
  have e := (pay_received A).fst.fst.fst.pair (pay_profile A).fst.fst
  refine ((p.fst.seq e).pair (p.snd.congr (fun i => (bareOrder (A i)).symm))).seq
    (pay_cropped z b ?_ ?_)
  · intro i
    exact Nat.cast_le.mpr ((A i).posted.size.trans (by have := space (X i);omega))
  intro i
  exact Nat.cast_le.mpr (show wide₁ (X i)+1 ≤ fund (X i) by have := space (X i);omega)


end NR15.Jet
