import NR15.Flag.PaleGateway
import NR15.Flag.WarmCopies
import NR15.Flag.VesselPaid
import NR15.Flag.WarmPrint
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Vessel
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR15.Run
open NR15.Tier Finset Module NR15.Flag.Numerical NR15.Flag.Ordered
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {N K J m n t i j k l h r o L S R : ℕ}
    {x : Cabinet F} {p : Level.Sound N x}
    {q q₀ q₁ : Fold.Slot x}
    {s : Fin N → ℤ} {ξ : Mem ℕ} {E : Pullback F N}
    {d : Bool} {ι : Type} {T : ι → ℝ}
    {δ : ℝ} {C : Relay.Solver F}
open Station.Menu

variable {x₀ : Task F} {v₀ : State F} {u : Gift F} {w : Parcel F}
    {y z : ℝ}


namespace Warm

open Ordered.Pale

abbrev Coupon (F : Type) := Hearth.Bid F × Brine.Request F × Mem ℕ
abbrev Rewrite (F : Type) := Hearth.Bid F × Ids × Grid F

def stamped (w : Rewrite F) : Hearth.Bid F :=
  let a := w.1
  let req := a.1.1.1
  let t : Slip.Ticket F := (req.1.1.1,req.1.1.2.1,w.2.1)
  let p : Torch.Page F := ((t,true),a.1.1.2.1.2)
  let b : Brine.Request F := ((t,req.1.2),req.2.1,w.2.2,req.2.2.2)
  (((b,p,a.1.1.2.2),a.1.2),a.2)

def restore (w : Coupon F) :=
  stamped (w.1,Mix.applyIds w.2.2 w.2.1.1.1.2.2,
    Brine.recover (Brine.pass w.2.1,w.1.1.1.1.2.1,w.2.2))

def affordable (w : Coupon F) (t : ℝ) :=
  (Bundle.count w.2.1.1.2.1.1:ℝ) ≤ t ∧ (Brine.capCost w.2.1:ℝ) ≤ t ∧
  ((Brine.pass w.2.1).1.1.1:ℝ) ≤ t ∧ (w.2.1.1.1.2.2.1:ℝ) ≤ t

theorem paid_restore {x : ι → Coupon F} (h₀ : Budget T) (u : ∀ i, affordable (x i) (T i)) :
    Paid F x (restore ∘ x) T := by
  have f := Fixed.var.paid (F:=F) x h₀
  have m := f.snd.fst
  have p := (f.snd.snd.pair m.fst.fst.snd.snd).seq (Mix.paid_reindex h₀ (fun i => (u i).2.2.2))
  have c := ((m.thenFixed Brine.fixed_pass h₀).pair
    (f.fst.fst.fst.fst.snd.fst.pair f.snd.snd)).seq (Brine.paid_recover h₀
      (fun i => (u i).1) (fun i => (u i).2.1) (fun i => (u i).2.2.1))
  exact (f.fst.pair (p.pair c)).thenFixed (show Fixed F stamped by circuit) h₀

end Warm
end NR15.Flag.Aux.Vessel
