import NR15.Flag.SummitBill
import NR15.Flag.CourseBill

/-! A uniform bill on the same task as the sweep, followed by
one final readout. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Bottom.Pass.Summit
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR53.Skew NR15.Run Finset Numerical Module
open NR15.Tier
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {ι : Type*} {T : ι → ℝ} {N R : ℕ}



open Course Sight Vault Atlas Echo
variable {δ : ℝ} {u : Bool}

variable {i j k h l t : ℕ}



abbrev Slab (F : Type) := Crown.Output F × ℕ
def work (δ : ℝ) (N R m : ℕ) := Course.price δ N R m + cost δ N R

def Proves (J : Relay.Solver F) (δ : ℝ) (a : Course.Task F) (b : Slab F) (t : ℝ) :=
  ∃ z, Course.Solves J δ a z t ∧ Fits δ (load a.1 z a.2.1 a.2.2.1) t ∧
    (output (load a.1 z a.2.1 a.2.2.1),a.2.1) = b

theorem paid_load (pos : 0 < δ) {J : Relay.Solver F}
    {a : ι → Course.Task F} {z : ι → Course.State F}
    (u : Budget T) (p : ∀ i, Course.Solves J δ (a i) (z i) (T i)) :
    Paid F a (fun i => load (a i).1 (z i) (a i).2.1 (a i).2.2.1) T := by
  have x := Paid.input (F:=F) (a:=a) (T:=T)
  have v := (Course.bill pos J).paid p
  have f : Fixed F (fun a : Course.Task F × Course.State F =>
      ((a.1.1,a.2),a.1.2.1,a.1.2.2.1)) := by circuit
  have m := (x.pair v).thenFixed f u
  have g : Paid F a (fun i => load (a i).1 (z i) (a i).2.1 (a i).2.2.1) T := by
    have l : ∀ i, (logFactor (a i).2.1:ℝ) ≤ T i := fun i =>
      (Course.covers pos _ _ _).2.2.1.trans (p i).1
    have j := (x.snd.fst.thenFixed Fixed.var.asInt u).seq
      (NR53.paid_log F (fun i => (a i).2.1) u l)
    have k := j.thenFixed (Fixed.var.inc (Fixed.num 1)) u
    have c : Fixed F (fun a : ((Vault.Shelf F × ℕ × ℕ) × ℕ) =>
      2 + (quota a.1.2.2 * 18 + 4 * (a.2*a.1.2.2))) := by circuit
    exact m.fst.pair (m.snd.fst.pair (m.snd.snd.pair (k.pair ((m.pair k).thenFixed c u))))
  exact g

theorem bill (pos : 0 < δ) (J : Relay.Solver F) : Bill F (Proves J δ) := by
  apply Bill.uniform
  intro I a b T h
  choose z p w e using h
  have u : Budget T := fun i => (w i).1
  have x := Paid.input (F:=F) (a:=a) (T:=T)
  have g := paid_load pos u p
  have r := paid_output pos w
  exact ((g.seq r).pair x.snd.fst).congr e

end NR15.Flag.Ordered.Bottom.Pass.Summit
