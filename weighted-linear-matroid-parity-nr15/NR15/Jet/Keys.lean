import NR15.Jet.Load
import NR15.Snow.Priority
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

open NR53.Nested NR53.Postorder.Split NR53.Postorder.Split.Pages
open NR53.Phys.Reader.Collect.Balance
abbrev keys (a : Return δ k x) := Snow.keys (wide₁ x) a.b.state a.table

variable (A : ∀ i, Return δ k (X i))
theorem pay_keys :
    Paid F (fun i => slipsIn (A i)) (fun i => keys (A i)) (fun i => settling (A i)) := by
  have r := fun i => (A i).read
  have h := paid_settled (fun i => (A i).z.1) (fun i => (A i).q.out.1)
    (m:=fun i => wide₁ (X i)) (U:=fun i => settling (A i))
    (fun i => by obtain ⟨_,j⟩ := (r i).grant;exact j.one) (fun i => (r i).width)
  have d := h.congr (f:= fun i => ((A i).z.1,(A i).table)) (fun i =>
    Prod.ext rfl (Prod.ext rfl (Snow.prices (A i).skin _)))
  choose j g using fun i => (r i).grant
  exact d.seq (Snow.pay_keys (fun i => (A i).skin) g)


end NR15.Jet
