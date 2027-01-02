import NR15.Flag.PaleCoupon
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

def coupon (v : Feed F) (P : Mem ℕ) : Coupon F := (bid v.1,v.2.2.1.1.1,P)

def accepted (v : Task F) (a : Hearth.Bid F) (u : Hearth.Seal F) : Gift F :=
  (u,(book v).2.1,store (book v).2.2 v.1.1 a)
def acceptedAt (v : Feed F) (P : Mem ℕ) :=
  let a := restore (coupon v P)
  accepted v.1 a (Hearth.endWhite a)

def quote (δ : ℝ) (P : Mem ℕ) : Row (Feed F) (Gift F) :=
  fun a u t => ∃ y, 1 ≤ y ∧ y ≤ t ∧ affordable (coupon a P) y ∧
    Hearth.spent δ (restore (coupon a P)) y ∧ acceptedAt a P = u

def replicas (δ : ℝ) (P : Mem ℕ) : Row (Feed F) (State F) :=
  fun a v t => ∃ u, quote δ P a u t ∧ size (a.1,u) t ∧ v = save (a.1,u)

theorem paid_quote (h : 0 < δ) :
    Bill F (fun a : Feed F × Mem ℕ => quote δ a.2 a.1) := by
  apply Bill.uniform
  intro I a b T r
  choose y m k g u l using r
  have t : Budget T := fun i => (m i).trans (k i)
  have v := Fixed.var.paid (F:=F) a t
  have p : Paid F a (fun i => coupon (a i).1 (a i).2) T :=
    (v.fst.fst.thenFixed bidFixed t).pair
      (v.fst.snd.snd.fst.fst.fst.pair v.snd)
  have c := p.seq ((paid_restore (fun i => m i) g).mono k)
  have z := c.seq ((Hearth.paid_end h u).mono k)
  exact (v.fst.fst.pair (c.pair z)).thenFixed
    (show Fixed F (fun i : Task F × Hearth.Bid F × Hearth.Seal F =>
      accepted i.1 i.2.1 i.2.2) by circuit) t |>.congr l

theorem paid_replicas (h : 0 < δ) :
    Bill F (fun a : Feed F × Mem ℕ => replicas δ a.2 a.1) := by
  apply Bill.uniform
  intro I a b T r
  choose u e k z using r
  have t : Budget T := fun i => (k i).1.1
  have g := (Fixed.var.paid (F:=F) a t).fst.fst.pair ((paid_quote h).paid (a:=a) e)
  exact (g.seq (paid_save k)).congr (fun i => (z i).symm)

theorem last (v : Task F) (a : Hearth.Bid F) (u : Hearth.Seal F) :
    (note (accepted v a u).2 v.1.1).2 = a := by simp [accepted,note,store]

theorem prior (v : Task F) (a : Hearth.Bid F) (u : Hearth.Seal F)
    (e : i < v.1.1) :
    note (accepted v a u).2 i = note (book v).2 i := by simp [accepted,note,store,e.ne]

end Warm
end NR15.Flag.Aux.Vessel
