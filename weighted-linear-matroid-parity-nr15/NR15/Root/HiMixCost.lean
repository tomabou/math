import NR15.Root.HiConvey
import NR15.Root.HiPayPatch

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 NR53.Branched Finset NR15.Tier NR15.Tier.Market NR15.Digit NR15.Flag.Aux.Epoch
open scoped Classical

namespace Glide
open NR15.Flag NR53.Forest NR53.Phys NR53.Phys.Uncut
variable {F : Type} [Field F] [DecidableEq F]
  {t : Stage F} {x : Digit.Frame F} {s : Search.Labels} {K W : Grid F} {p : Mouth.Scale}
  {j c b : ℕ} {δ : ℝ} {v : Body F}
open NR53.Branched.Restart NR53.Front NR53.Phys.Reader
variable {I : Type*}
  {T : I → Digit.Stage F} {X : I → Digit.Frame F} {M P R Q : I → ℕ} {A : I → Branched.Sheet F}


theorem pay_controls (a : I → Branched.Sheet F) (g : ∀ i, runsReady (a i).1) :
    Paid F (fun i => limited (a i))
      (fun i => Logbook.bitsAt (a i).1.1.1.1.1.1 (initialArchive (a i).1) (a i).2.2)
      (fun i => openTime (a i)) := by
  let U := fun i => openTime (a i)
  let N := fun i => (a i).1.1.1.1.1.1
  let Q := fun i => Reduce.pack (N i) (initialArchive (a i).1)
  let P := fun i => (a i).2.2.2
  have b := fun i => open_bounds (a i)
  have y := Paid.input (F:=F) (a:=fun i => limited (a i)) (T:=U)
  have r := y.fst.seq ((control_compacted (fun i => (a i).1) g).mono (fun i => (b i).2.1))
  have d := y.fst.fst.fst.fst.fst.fst
  have s := Reduce.Peel.paid_projection N Q P (T:=U) (fun i => (b i).1)
    (fun i => (Nat.cast_le.mpr (ticket_pack _)).trans (b i).2.2.1)
  exact ((d.pair (r.pair y.snd.snd.snd)).seq s).snd.fst

def stack (t : Stage F) (x : Digit.Frame F) (W : Grid F) :=
  (((Digit.bare (Station.freshen t x),(Station.gridAt t x).2),patch t x W),mix x)

theorem pay_stack (p : 0 < δ)
    (q : ∀ i, Press.Ready δ (T i) (X i) (X i).1.1 (M i) (Q i) (P i) (R i))
    (W : I → Grid F) :
    Paced F (fun i => (Renew.input (T i) (X i) (X i).1.1,W i))
      (fun i => stack (T i) (X i) (W i))
      (fun i => Press.bill δ (M i) (Q i) (P i)) (fun i => logFactor (P i)) := by
  choose b z using fun i => (q i).grant
  have t := Press.pay_page q
  have g := pay_controls (fun i => Renew.page (T i) (X i) (X i).1.1) (fun i => (z i).old.runs)
  have k := t.seq (g.mono (fun i => (z i).openTime))
  exact (Logbook.pay_rebuild p q W).pair ((Paid.input.fst.seq k).paced _)

end Glide
end NR15.Root.High
