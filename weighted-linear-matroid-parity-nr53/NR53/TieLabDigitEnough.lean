import NR53.TieLabDigitRecord

/-! Account for the ordered directory read and terminal compression. -/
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

section
variable (t : Phase.Trial F) (ed : Edition F δ)

def readAt := Phys.Bands.Level.rate (Branched.start (storeAt t ed) 0)

def fee : ℝ := runPrice t ed.e ed.z + Tight.linear t + readAt t ed +
  Tight.priceOut (parts t ed) + Bundle.fullRate (9/4+δ) (result t ed)

theorem full_pos :
    Budget (fun i : Phase.Trial F => Bundle.fullRate (9/4+δ) (result i ed)) :=
  (Bundle.square_rate (by linarith [ed.e.pos] : 2 < (9:ℝ)/4+δ)
    (x:=fun i => result i ed) (fun i => prepared i ed)).budget.mul
    (Budget.of_nat fun _ => logFactor_pos _)

theorem directory_ready :
    Phys.Bands.Level.Sound (width (ed.data t).2) (Branched.start (storeAt t ed) 0) :=
  Rounds.key_sound (ed.good t).full.ready (ed.good t).ordered

end

/-! A single linear allowance pays for each address vector. -/
structure Ample (r p : ℕ) (a b c d T : ℝ) : Prop where
  one : 1 ≤ T
  run : a ≤ T
  rows : (r:ℝ) ≤ T
  pairs : (p:ℝ) ≤ T
  legs : ((2*p:ℕ):ℝ) ≤ T
  read : b ≤ T
  emit : c ≤ T
  pack : d ≤ T

theorem ample (r p : ℕ) {a b c d : ℝ}
    (w : 1 ≤ a) (x : 1 ≤ b) (y : 1 ≤ c) (z : 1 ≤ d) :
    Ample r p a b c d (a + ((r:ℝ)+2*p+1) + b + c + d) := by
  have i := Nat.cast_nonneg (α:=ℝ) p
  have j := Nat.cast_nonneg (α:=ℝ) r
  constructor <;> push_cast <;> linarith only [w,x,y,z,i,j]

/-! The trial fee pays for all output operations. -/
section
variable (t : Phase.Trial F) (ed : Edition F δ)

theorem enough : Ample t.x.rows t.x.pairs (runPrice t ed.e ed.z) (readAt t ed)
    (Tight.priceOut (parts t ed)) (Bundle.fullRate (9/4+δ) (result t ed))
    (fee t ed) :=
  ample _ _ (run_pos t ed.e ed.z) (Phys.Bands.Level.rate_ge _)
    (Tight.out_bound (parts t ed)) (full_pos ed t)

/-! Use the complete trial fee as the common budget. -/
def totalFee (ed : Edition F δ) := fun i => fee i ed
def lock (ed : Edition F δ) := fun i => pause i ed.z

theorem budget_fee : Budget (totalFee ed) := fun i => (enough i ed).one

theorem budget_run :
    Paced F Phase.Trial.input (fun i => display (ed.data i)) (totalFee ed) (lock ed) :=
  ed.cost.mono (fun i => (enough i ed).run)

/-! Read the ordered terminal layer using the last dictionary and the actual labels. -/
theorem paid_parts :
    Paced F Phase.Trial.input (fun i => parts i ed) (totalFee ed) (lock ed) := by
  have a := fun i => enough i ed
  have g := budget_fee ed
  have u : Paid F Phase.Trial.input Phase.Trial.input (totalFee ed) := Paid.input
  have l := budget_run ed
  let b := fun i : Trial F => (i.x,basis i ed)
  let m := fun i : Trial F => Phys.Roll.labels i.x (basis i ed)
  let j := fun i : Trial F => tips i ed
  have y := (u.fst.alongside l.snd.fst.fst).thenPaid
    (Terminal.labels_cost b (fun i => (mask_best i ed).best.1) g
      (fun i => (a i).rows) (fun i => (a i).pairs))
  have w := ((u.fst.fst.snd.alongside y).pair l.snd.snd.snd.snd).thenPaid
    (Terminal.translate_cost (fun i => i.x.pairs) m j g (fun i => (a i).pairs) (fun i => (a i).legs))
  let z := fun i : Trial F => Branched.start (storeAt i ed) 0
  let n := fun i : Trial F => width (ed.data i).2
  have r := Phys.Bands.Level.Print.paid_file n z (fun i => directory_ready i ed)
  have c := (Fixed.var.pair (Fixed.num 0)).seq (Branched.fixed_start (F:=F))
  have f := (l.snd.snd.fst.thenPaid (c.paid _ g)).thenPaid (r.mono (fun i => (a i).read))
  exact u.fst.fst.alongside ((y.pair w).pair f)

end

end NR53.Branched.Rescan.Outer
