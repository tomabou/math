import NR15.Port.Assemble
import NR15.Port.Fare
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Port

open NR53 NR53.Branched NR53.Branched.Restart NR53.Branched.UpperFile
open NR53.Phys NR53.Phys.Reader.Collect.Balance NR53.Front
open NR53.Postorder NR53.Postorder.Split NR53.Postorder.Split.Pages
open NR53.Postorder.Split.Pages.Compressed
open NR15.Tier.Study (span radius)
open NR15.Digit NR15.Flag NR15.Flag.Renew Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {δ : ℝ}
  {t : Stage F} {x : Digit.Frame F} {n p h m d j k b N H : ℕ}
  {T : I → Stage F} {X : I → Digit.Frame F} {U : I → ℝ}

theorem pay_depart (p : 0 < δ) (c : ∀ i, Station.Trimmed (T i) (X i) (span (T i)))
    (k : 2 ≤ d) (a : 1 ≤ j) :
    Paced F (fun i => (T i).record (X i)) (fun i => start (T i) (X i))
      (fun i => Mid.budget δ d 0 0 (T i)) (fun i => (T i).limit j) := by
  let R := fun i => (T i).record (X i)
  let B := fun i => toll δ d (T i)
  let Q := fun i => (T i).limit j
  have z : Paced F R R B Q := Paced.input
  have w := fun i => (c i).toState.stay
  have q := paid_turn p w
  have r := q.mono (U:=B) (fun i => within (c i) k p)
  have u := higher_reserve (Q:=Q) r 72001 (fun i =>
    let b := Tier.Study.radius_bound (T i)
    ((w i).lag_le b.1 b.2.2).trans (Tier.Study.scaled_lag _ a))
  have g := (z.pair z.snd.fst.fst).seq u
  have h := fun i => polish (c i)
  have y := paid_issue p h (fun i => within (h i).toTrimmed k p)
    (fun i => (broad (T i) d p).2.1) (fun i => (broad (T i) d p).2.2)
  exact ((z.fst.pair g.fst).thenPaid y).grow 1000000000 (fun i => by
    change toll δ d (T i) ≤ _
    unfold toll
    norm_num)

theorem kickoff (p : 0 < δ) (k : 2 ≤ d) (a : 1 ≤ j) :
    Paced F (fun i : Mid.Engine.First F => Mid.Engine.src i.t i.x)
      (fun i => start i.t i.x) (fun i => Mid.budget δ d 0 0 i.t) (fun i => i.t.limit j) :=
  Paced.input.fst.seq (pay_depart p (fun i => i.good) k a)


end NR15.Port
